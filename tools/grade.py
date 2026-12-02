"""Gate 0, step 5: the grader.

Grades candidate Lean files for one item (design section 3):
1. admission: the first fenced code block (or the whole text of a bare .lean
   file), the import whitelist (Mathlib modules must exist), and a lint for
   fatal constructs, with an allowlist of attributes;
2. elaboration (rtelab), one sandboxed process per candidate, keeping Lean's
   error-recovered environment: a failed proof becomes a synthetic sorry and
   the declaration stays; a failed statement leaves the declaration out or
   with sorry in its type;
3. to 5. the checker (rtcheck), in a separate sandboxed process that reads the
   candidate's exported constants and loads everything else from the trusted
   build: each target's elaboration status, computed from the exported
   terms; comparison (S2); axioms (S3); and the kernel's acceptance of every
   candidate constant;
6. one record per candidate, written as JSON Lines.

Nothing the elaboration writes is trusted, because code in the candidate file
can run while it is elaborated. Every score comes from the checker; the
elaboration's own report gives only messages and the clean-compile flag.

The sandbox (sandboxed()):
- fresh network, mount, PID, UTS and IPC namespaces: no network interface but
  loopback, no other process visible, and every process in the namespace
  killed when its first process exits, or when the grader dies;
- a root of its own: only the listed folders, the system libraries,
  /dev/null, /dev/urandom, a read-only /proc and empty /tmp and /run exist,
  so no host socket, device or file outside the list can even be named;
- no capabilities at all (empty bounding, inheritable and ambient sets, the
  no-root securebits, no_new_privs), so no device nodes, mounts, module or
  BPF loading; no core dumps; limits on file size and on CPU time per
  process; the archive's thread stack size;
- landrun (Landlock) allows reading and running only the toolchain and the
  grader's binaries, reading only the listed folders, and writing only the
  candidate's own scratch folder, which is mounted nosuid, nodev and noexec
  (so no library written there can be loaded); signals and abstract UNIX
  sockets are scoped to the sandbox;
- limits on the whole process tree: memory and tasks (threads included) by a
  control group where the kernel offers one (otherwise by the watchdog),
  wall-clock time by the grader's watchdog, and the scratch folder's size
  and file count by a size-limited tmpfs the grader mounts over it (where
  it cannot mount one, by the watchdog).

For rtelab the readable folders are a per-item farm of the project's compiled
files that the context file needs (the item's own files are absent, which is
checked before every run), the compiled context file, and the packages'
libraries. The grader keeps its own files outside the scratch folder and
copies the outputs out without following links.

Usage:
    python3 tools/grade.py --item M06 --candidates FILE_OR_DIR ... --out DIR \\
        --archive PATH --toolchain PATH --tools PATH --landrun PATH --work PATH
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import threading
import time
import uuid

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
from harness_files import lean_options  # noqa: E402
from lean_lex import header, scrub  # noqa: E402
import metrics  # noqa: E402
from source_facts import parse_header, project_modules, require  # noqa: E402

STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
GRADER_FILES = ["tools/grade.py", "tools/lean_lex.py", "tools/metrics.py", "tools/source_facts.py",
                "tools/harness_files.py", "tools/lean/RtElab.lean", "tools/lean/RtCheck.lean",
                "tools/lean/Shim/Lake.lean", "tools/lean/Shim/Which.lean", "tools/lean/Shim/Git.lean",
                "tools/lean/lakefile.toml", "tools/lean/lake-manifest.json",
                "tools/comparator/v4.33.0-ports.patch"]
CANDIDATE_MODULE = "RoundTrip.Candidate"
NAME_OK = re.compile(r"^[A-Za-z0-9_.-]+$")
# The kernel's budget for one definitional-equality check (S2b), in thousands
# of heartbeats: Lean's default maxHeartbeats.
DEFEQ_HEARTBEATS = 200000
# The proven-equal tier (docs/equivalence.md): at most this many equality
# proofs per score per candidate. All strategies share a Lean process with
# an inactivity deadline of EQUIV_TIMEOUT seconds and half the sandbox's memory.
EQUIV_ATTEMPTS = 10
EQUIV_STRATEGIES = 9
EQUIV_TIMEOUT = 360
EQUIV_FILE = re.compile(r"^Proof[0-9a-f]+-[0-9]+\.(lean|out)$")
EQUIV_REF = re.compile(r"equiv/(Proof[0-9a-f]+-(?:[0-9]+|\*)\.lean)")


def equiv_memory_mib(memory_mib):
    return max(1024, memory_mib // 2)


def equiv_check_seconds(candidates):
    """The most time the proven-equal tier can take for this many candidates."""
    return 2 * EQUIV_ATTEMPTS * EQUIV_TIMEOUT * candidates


def missing_equiv_files(rows, folder):
    """Proof files that the rows' notes name but that are not in `folder`."""
    have = set(os.listdir(folder)) if os.path.isdir(folder) else set()
    missing = []
    for r in rows:
        for ref in EQUIV_REF.findall(" ".join(r.get(k) or "" for k in ("note", "kernel_note"))):
            if "*" in ref:
                pre = ref.split("*")[0]
                ok = any(f.startswith(pre) and f.endswith(".lean") and f[:-5] + ".out" in have for f in have)
            else:
                ok = ref in have and ref[:-5] + ".out" in have
            if not ok and ref not in missing:
                missing.append(ref)
    return missing

# --- Stage 1: admission -----------------------------------------------------

OPEN_FENCE = re.compile(r"(?m)^[ \t]{0,3}(`{3,}|~{3,})[^\n]*\n")


def extract_lean(text, bare):
    """(code, truncated). A bare file is taken whole; a model response must
    contain a fenced code block (``` or ~~~). An empty block is no code."""
    if bare:
        return text, False
    m = OPEN_FENCE.search(text)
    if not m:
        return None, False
    fence = m.group(1)
    close = re.compile(r"(?m)^[ \t]{0,3}%s%s*[ \t]*$" % (re.escape(fence), re.escape(fence[0])))
    c = close.search(text, m.end())
    code, truncated = (text[m.end():], True) if c is None else (text[m.end():c.start()], False)
    if not code.strip():
        return None, truncated
    return code, truncated


def kw(*words):
    """A keyword, not part of a longer name, a field (`.x`) or a «name»."""
    return re.compile(r"(?<![\w.'«!?])(?:%s)(?![\w'!?»])" % "|".join(re.escape(w) for w in words))


FATAL = [
    (kw("axiom"), "axiom"),
    (kw("opaque"), "opaque"),
    (kw("unsafe"), "unsafe"),
    (kw("native_decide"), "native_decide"),
    (re.compile(r"\+native(?![\w'])|(?<![\w.])native\s*:=\s*true\b|(?<![\w'])(?:Lean\.)?ofReduce(?:Bool|Nat)(?![\w'])"),
     "native evaluation"),
    (kw("implemented_by"), "implemented_by"),
    (kw("extern"), "extern"),
    (kw("initialize", "builtin_initialize"), "initialize"),
    (kw("macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
        "simproc", "dsimproc", "simproc_decl", "dsimproc_decl"), "macro, syntax, elab or simproc command"),
    (re.compile(r"#eval|#guard(?![\w'])|(?<![\w.'«])(?:run_cmd|run_elab|run_meta|run_tac)(?![\w'»])"),
     "#eval, #guard, run_cmd or run_tac"),
    (re.compile(r"(?<![\w.])set_option\s+(?:debug|trace\.debug)\b"), "debug option"),
    (re.compile(r"eval%"), "eval%"),
    (kw("by_elab", "binder_predicate", "test_extern", "cbv_simproc", "cbv_simproc_decl", "plausible",
        "slim_check", "add_aesop_rules", "polyrith", "register_simp_attr", "register_option"),
     "a command or tactic that runs code"),
    (re.compile(r"(?<![\w'.«])builtin_\w+"), "a builtin command"),
    (re.compile(r"#(?:leansearch|loogle|moogle)\b"), "a search command"),
    (re.compile(r"(?<![\w'.«])(?:Lean\.)?reduce(?:Bool|Nat)(?![\w'])"), "native evaluation"),
    (re.compile(r"\baesop\??\s*\([^)]*\badd\b"), "aesop (add ...)"),
    # Lean's meta-programming and IO: a candidate rebuilding a mathematical
    # module never needs them, and with them an aesop rule or a tactic could
    # run code.
    (re.compile(r"(?<![\w'.«!?])(?:[\w'.]*\.)?(?:IO|EIO|BaseIO|TacticM|MetaM|CoreM|TermElabM|CommandElabM|MacroM|"
                r"RuleTac|SingleRuleTac|TacGen|unsafeBaseIO|unsafeIO|unsafeEIO|loadDynlib)(?![\w'!?»])"
                r"|(?<![\w'.«])(?:Lean\.(?:Elab|Meta|Parser|Compiler|Environment)|System)\.\w"),
     "Lean's meta-programming or IO"),
]

# Attributes a candidate may use: those that only mark a declaration, register
# it as a lemma or instance, or generate declarations with Mathlib's own
# (trusted) code. Attributes that register a declaration as code to run inside
# Lean (elaborators, tactics, norm_num or positivity extensions, delaborators,
# linters) are not here. Taken from the attributes used in the archive and in
# Mathlib at the pins.
ALLOWED_ATTRS = {
    "instance", "simp", "to_additive", "expose", "no_expose", "simps", "deprecated", "reassoc", "to_dual",
    "norm_cast", "push_cast", "fun_prop", "ext", "reducible", "irreducible", "semireducible",
    "instance_reducible", "implicit_reducible", "gcongr", "inherit_doc", "grind", "stacks", "kerodon",
    "wikidata", "lmfdb", "elab_as_elim", "elab_without_expected_type", "to_fun", "aesop", "nolint",
    "mk_iff", "mfld_simps", "continuity", "measurability", "compactness", "closedness", "mono", "coe",
    "elementwise", "trans", "symm", "refl", "congr", "nontriviality", "push", "pull", "push_end",
    "pull_end", "bound", "bound_forward", "rclike_simps", "parity_simps", "rify_simps", "qify_simps",
    "zify_simps", "integral_simps", "ghost_simps", "coassoc_simps", "functor_norm", "monad_norm",
    "polynomial_pre", "polynomial_post", "polynomial_infer_base", "int_toBitVec", "fin_omega",
    "reduce_mod_char", "arith_mult", "enat_to_nat_coe", "enat_to_nat_top", "pnat_to_nat_coe",
    "sheaf_restrict", "mon_tauto", "typevec", "pp_with_univ", "pp_nodot", "pp_using_anonymous_constructor",
    "match_pattern", "alias_in", "to_app", "inline", "noinline", "macro_inline", "specialize",
    "induction_eliminator", "cases_eliminator", "notation_class", "univ_out_params", "default_instance",
    "algebraize", "is_poly", "higher_order", "use_set_notation_for_order", "set_notation_for_order",
    "to_set_notation", "class", "defeq", "backward_defeq", "eqns", "recursor", "variable_alias",
    "to_additive_dont_translate", "to_additive_ignore_args", "to_additive_do_translate",
    "to_dual_dont_translate", "to_dual_ignore_args", "to_dual_do_translate", "local", "scoped",
}


def _close_bracket(s, i):
    """Index of the `]` that closes the `[` at s[i], counting nesting."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "[":
            depth += 1
        elif s[j] == "]":
            depth -= 1
            if depth == 0:
                return j
    return len(s)


def _split_top(s, sep=","):
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


ATTR_OPEN = re.compile(r"@\[|(?<![\w.'])attribute\s*\[")


def attribute_names(body):
    """Every attribute name the scrubbed text uses, in `@[...]` and
    `attribute [...]`, including those given as `attr := ...` inside."""
    names = []
    for m in ATTR_OPEN.finditer(body):
        start = m.end() - 1
        inner = body[start + 1:_close_bracket(body, start)]
        stack = [inner]
        while stack:
            text = stack.pop()
            for part in _split_top(text):
                words = part.strip().split()
                while words and words[0] in ("local", "scoped", "-"):
                    words = words[1:]
                if words:
                    names.append(re.split(r"[(\"\[{]", words[0].lstrip("-"))[0].rstrip("!?↓←*"))
                for a in re.finditer(r"\battr\s*:=\s*", part):
                    rest = part[a.end():]
                    stack.append(rest.split(")")[0])
    return [n for n in names if n]


def admit(code, item_id, module_exists=None):
    """Stage 1. Returns (ok, failure code, detail, imports)."""
    if code is None:
        return False, "E1", "no Lean code block", []
    info, _, _ = header(code)
    imports = info["imports"]
    if info["prelude"]:
        return False, "E2", "prelude is not allowed", imports
    first = "RoundTrip.Context.%s" % item_id
    if not imports or imports[0] != first:
        return False, "E2", "the first import must be %s" % first, imports
    bad = [m for m in imports[1:] if not (m == "Mathlib" or m.startswith("Mathlib."))]
    if bad:
        return False, "E2", "imports outside the whitelist: %s" % ", ".join(bad), imports
    if module_exists is not None:
        missing = [m for m in imports[1:] if not module_exists(m)]
        if missing:
            return False, "E2", "imports of modules that do not exist: %s" % ", ".join(missing), imports
    body = scrub(code, blank_strings=True)
    for pat, what in FATAL:
        if pat.search(body):
            return False, "E2", "forbidden construct: %s" % what, imports
    attrs = attribute_names(body)
    bad = sorted({a for a in attrs if a not in ALLOWED_ATTRS})
    if bad:
        return False, "E2", "attributes outside the allowlist: %s" % ", ".join(bad), imports
    # Aesop rules may name a tactic to run, which is code.
    for m in ATTR_OPEN.finditer(body):
        start = m.end() - 1
        inner = body[start + 1:_close_bracket(body, start)]
        if re.search(r"\baesop\b", inner) and re.search(r"\btactic\b", inner):
            return False, "E2", "an aesop rule that runs a tactic", imports
    return True, None, "", imports


# --- Files ------------------------------------------------------------------

def module_olean(lib, module):
    return os.path.join(lib, *module.split(".")) + ".olean"


def prepare_farm(args, item, modules):
    """Per-item folder of the project's compiled files that the item's context
    file needs: the item's closure, without the item itself. Reused only if
    every file is still the build's current file (same inode, size and time)."""
    farm = os.path.join(args.work, "sandbox", item["id"], "lib", "lean")
    src_lib = os.path.join(args.archive, ".lake", "build", "lib", "lean")
    # Only imports reachable from this item participate in its farm.
    # Reading every archive header costs minutes even for a two-module closure.
    need = set()
    pending = [item["module"]] if modules else []
    while pending:
        with open(os.path.join(args.archive, modules[pending.pop()]), encoding="utf-8") as src:
            _, imports = parse_header(src.read())
        for name in imports:
            if name in modules and name not in need:
                need.add(name)
                pending.append(name)
    need = sorted(need)
    require(item["module"] not in need, "the item is in its own closure")
    ctx = module_olean(os.path.join(args.work, "harness-build", "lib", "lean"), "RoundTrip.Context." + item["id"])
    require(os.path.exists(ctx), "context file not compiled: %s" % ctx)

    def stamp(p):
        st = os.stat(p)
        return [st.st_ino, st.st_size, st.st_mtime_ns]

    want = {m: stamp(module_olean(src_lib, m)) for m in need if os.path.exists(module_olean(src_lib, m))}
    require(len(want) == len(need), "not built yet: %s" % ", ".join(m for m in need if m not in want))
    ctx_hash = hashlib.sha256(open(ctx, "rb").read()).hexdigest()
    marker = os.path.join(args.work, "sandbox", item["id"], "farm.json")
    if os.path.exists(marker):
        old = json.load(open(marker))
        if old.get("modules") == want and old.get("context_sha256") == ctx_hash and all(
                os.path.exists(module_olean(farm, m)) and stamp(module_olean(farm, m)) == want[m] for m in need):
            return farm
    if os.path.exists(farm):
        shutil.rmtree(farm)
    for m in need:
        dst = module_olean(farm, m)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        os.link(module_olean(src_lib, m), dst)
    dst = module_olean(farm, "RoundTrip.Context." + item["id"])
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copy2(ctx, dst)
    json.dump({"modules": want, "context_sha256": ctx_hash}, open(marker, "w"))
    return farm


def package_libs(archive):
    base = os.path.join(archive, ".lake", "packages")
    return sorted(os.path.join(base, p, ".lake", "build", "lib", "lean") for p in os.listdir(base)
                  if os.path.isdir(os.path.join(base, p, ".lake", "build", "lib", "lean")))


def require_unreachable(paths, item, archive):
    """None of the folders the elaboration sandbox may read holds the item's
    module, its challenge file or the archive's sources."""
    rel = item["module"].replace(".", os.sep)
    challenge = os.path.join("RoundTrip", "Challenge", item["id"])
    src = os.path.realpath(os.path.join(archive, item["path"]))
    srcroot = os.path.realpath(os.path.join(archive, "src"))
    for p in paths:
        rp = os.path.realpath(p)
        require(not src.startswith(rp + os.sep) and not srcroot.startswith(rp + os.sep),
                "a sandbox folder contains the archive's sources: %s" % p)
        for r in (rel, challenge):
            for ext in (".olean", ".ilean", ".olean.server", ".olean.private", ".ir", ".c", ".lean"):
                require(not os.path.exists(os.path.join(rp, r + ext)),
                        "a sandbox folder holds %s%s: %s" % (r, ext, p))


def safe_copy(dir_path, rel_parts, dst, limit):
    """Copy dir_path/rel_parts... to dst without following any link, only if it
    is a regular file of at most `limit` bytes. Returns an error or None."""
    flags = os.O_RDONLY | os.O_NOFOLLOW
    try:
        fd = os.open(dir_path, flags | os.O_DIRECTORY)
    except OSError as e:
        return "cannot open %s: %s" % (dir_path, e.strerror)
    try:
        for part in rel_parts[:-1]:
            nfd = os.open(part, flags | os.O_DIRECTORY, dir_fd=fd)
            os.close(fd)
            fd = nfd
        f = os.open(rel_parts[-1], flags | os.O_NONBLOCK, dir_fd=fd)
    except OSError as e:
        os.close(fd)
        return "cannot open %s: %s" % ("/".join(rel_parts), e.strerror)
    os.close(fd)
    try:
        st = os.fstat(f)
        if not stat.S_ISREG(st.st_mode):
            return "%s is not a regular file" % "/".join(rel_parts)
        if st.st_size > limit:
            return "%s is larger than %d bytes" % ("/".join(rel_parts), limit)
        with os.fdopen(f, "rb", closefd=False) as src, open(dst, "wb") as out:
            shutil.copyfileobj(src, out)
        return None
    finally:
        os.close(f)


# --- Limits -------------------------------------------------------------------

OUTPUT_CAP = 4 << 20
FSIZE = 2 << 30


def cgroup_lock(*, exclusive):
    # Shared leases span creation, joining, the running child and cleanup.
    # A killed owner releases its lease automatically.
    import fcntl
    path = os.path.join("/tmp", "rtgrade-cgroup.lock")
    fd = os.open(path, os.O_CREAT | os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, 0o644)
    lock = os.fdopen(fd, "rb")
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise OSError("invalid cgroup lock file")
        fcntl.flock(fd, (fcntl.LOCK_EX | fcntl.LOCK_NB) if exclusive else fcntl.LOCK_SH)
    except BaseException:
        lock.close()
        raise
    return lock


def scrub_paths(text, work, scratch=None, *, archive=None, toolchain=None, synthetic=None):
    paths = ((scratch, "<check>"), (work, "<work>"), (synthetic, "<synthetic>"),
             (archive, "<archive>"), (toolchain, "<toolchain>"), (ROOT, "<repo>"))
    for path, label in paths:
        if path:
            for prefix in (os.path.abspath(path), os.path.realpath(path)):
                text = text.replace(prefix + os.sep, label + "/")
    return text


class Cgroup:
    """A control group for one sandbox: memory and task limits enforced by the
    kernel. Version 1 (memory and pids controllers) or version 2. None of
    this is available on every machine; without it the watchdog limits
    memory and tasks by sampling."""

    def __init__(self, mem_bytes, max_tasks):
        self.lock = cgroup_lock(exclusive=False)
        self.paths, self.kind = [], None
        name = "rtgrade-%s" % uuid.uuid4().hex[:12]
        base = "/sys/fs/cgroup"
        try:
            if os.path.exists(os.path.join(base, "cgroup.controllers")):
                p = os.path.join(base, name)
                os.mkdir(p)
                self.paths = [p]
                self._w(p, "memory.max", mem_bytes)
                self._w(p, "memory.swap.max", 0, optional=True)
                self._w(p, "pids.max", max_tasks)
                self.kind = "v2"
            elif os.path.isdir(os.path.join(base, "memory")) and os.path.isdir(os.path.join(base, "pids")):
                pm, pp = os.path.join(base, "memory", name), os.path.join(base, "pids", name)
                os.mkdir(pm)
                self.paths.append(pm)
                os.mkdir(pp)
                self.paths.append(pp)
                self._w(pm, "memory.limit_in_bytes", mem_bytes)
                self._w(pm, "memory.memsw.limit_in_bytes", mem_bytes, optional=True)
                self._w(pp, "pids.max", max_tasks)
                self.kind = "v1"
        except OSError:
            self.close()
            self.paths, self.kind = [], None

    @staticmethod
    def _w(p, f, v, optional=False):
        try:
            with open(os.path.join(p, f), "w") as h:
                h.write(str(v))
        except OSError:
            if not optional:
                raise

    def join_command(self):
        """Shell commands that put the calling shell (and so everything it
        starts) into the group."""
        return ["echo $$ > %s" % shlex.quote(os.path.join(p, "cgroup.procs")) for p in self.paths]

    def _read(self, p, f):
        try:
            return open(os.path.join(p, f)).read()
        except OSError:
            return ""

    def peak_kib(self):
        for p in self.paths:
            v = self._read(p, "memory.max_usage_in_bytes") or self._read(p, "memory.peak")
            if v.strip().isdigit():
                return int(v) // 1024
        return None

    def limit_hit(self):
        for p in self.paths:
            ev = self._read(p, "memory.events") + self._read(p, "memory.oom_control")
            # Only an OOM kill counts: usage that touches the limit and is
            # reclaimed (the page cache of the files read) is no failure.
            m = re.search(r"oom_kill (\d+)", ev)
            if m and int(m.group(1)) > 0:
                return "memory"
            m = re.search(r"max (\d+)", self._read(p, "pids.events"))
            if m and int(m.group(1)) > 0:
                return "processes"
        return None

    def kill_all(self):
        for p in self.paths:
            for pid in self._read(p, "cgroup.procs").split():
                try:
                    os.kill(int(pid), signal.SIGKILL)
                except (OSError, ValueError):
                    pass

    @staticmethod
    def sweep_mounts(work):
        """Unmount scratch tmpfs mounts left by a grader that was killed."""
        prefixes = [os.path.join(work, d) + os.sep for d in ("scratch", "grading", "sandbox-roots")]
        try:
            lines = open("/proc/self/mounts").read().splitlines()
        except OSError:
            return
        for line in lines:
            parts = line.split()
            if len(parts) > 2 and parts[2] == "tmpfs" and any(parts[1].startswith(p) for p in prefixes):
                subprocess.run(["umount", "-l", parts[1]], capture_output=True)

    @staticmethod
    def sweep():
        """Remove empty groups left by a grader that was killed."""
        try:
            lease = cgroup_lock(exclusive=True)
        except BlockingIOError:
            return  # A live sandbox owns a lease. Its successor can sweep.
        with lease:
            Cgroup._sweep_empty()

    @staticmethod
    def _sweep_empty():
        base = "/sys/fs/cgroup"
        for d in [base, os.path.join(base, "memory"), os.path.join(base, "pids")]:
            try:
                names = [n for n in os.listdir(d) if n.startswith("rtgrade-")]
            except OSError:
                continue
            for n in names:
                try:
                    os.rmdir(os.path.join(d, n))
                except OSError:
                    pass

    def close(self):
        for _ in range(50):
            self.kill_all()
            if all(not self._read(p, "cgroup.procs").split() for p in self.paths):
                break
            time.sleep(0.1)
        for p in self.paths:
            try:
                os.rmdir(p)
            except OSError:
                pass

        self.lock.close()


class ScratchMount:
    """A size-limited tmpfs over a scratch folder, mounted by the grader, so
    that the kernel enforces the disk and file-count limits. Where mounting is
    not possible the watchdog checks the folder's size instead."""

    def __init__(self, path, size_mib, max_files):
        self.path = path
        r = subprocess.run(["mount", "-t", "tmpfs", "-o", "size=%dm,nr_inodes=%d,mode=755,nosuid,nodev,noexec"
                            % (size_mib, max_files + 16), "tmpfs", path], capture_output=True)
        self.mounted = r.returncode == 0

    def full(self):
        if not self.mounted:
            return False
        st = os.statvfs(self.path)
        return st.f_bavail * st.f_frsize < (1 << 20) or st.f_favail < 2

    def close(self):
        if self.mounted:
            subprocess.run(["umount", "-l", self.path], capture_output=True)
            self.mounted = False


def _tree(pid):
    seen, stack = [], [pid]
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.append(p)
        try:
            for tid in os.listdir("/proc/%d/task" % p):
                try:
                    with open("/proc/%d/task/%s/children" % (p, tid)) as f:
                        stack += [int(x) for x in f.read().split()]
                except OSError:
                    pass
        except OSError:
            pass
    return seen


def _status(pid):
    rss, threads = 0, 1
    try:
        with open("/proc/%d/status" % pid) as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    rss = int(line.split()[1])
                elif line.startswith("Threads:"):
                    threads = int(line.split()[1])
    except OSError:
        pass
    return rss, threads


def _usage(path, max_files):
    """Bytes allocated and number of entries under path (stops counting past
    max_files)."""
    total, count, stack = 0, 0, [path]
    while stack and count <= max_files:
        d = stack.pop()
        try:
            with os.scandir(d) as it:
                for e in it:
                    count += 1
                    try:
                        st = e.stat(follow_symlinks=False)
                    except OSError:
                        continue
                    total += st.st_blocks * 512
                    if stat.S_ISDIR(st.st_mode):
                        stack.append(e.path)
        except OSError:
            pass
    return total, count


def run_limited(cmd, args, timeout, cgroup, watch_dirs=(), cpu_limit=None):
    """Run cmd under the wall-clock, memory, task and disk limits, killing the
    whole process tree when one is passed. The CPU-time limit is the
    kernel's (prlimit); it is recognized afterwards from the CPU time used."""
    mem_kib, max_tasks = args.memory_mib * 1024, args.max_procs
    disk_bytes, max_files = args.disk_mib << 20, args.max_files
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    buf = bytearray()

    def reader():
        for chunk in iter(lambda: p.stdout.read(65536), b""):
            buf.extend(chunk)
            if len(buf) > OUTPUT_CAP:
                del buf[:len(buf) - OUTPUT_CAP]

    th = threading.Thread(target=reader, daemon=True)
    th.start()
    start = time.time()
    peak, limit, last_disk = 0, None, 0.0
    while True:
        pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        if pid:
            break
        tree = _tree(p.pid)
        rss, tasks = 0, 0
        for q in tree:
            r, t = _status(q)
            rss += r
            tasks += t
        peak = max(peak, rss)
        if limit is None:
            # The kernel has refused memory or a task: stop the whole tree.
            limit = cgroup.limit_hit() if cgroup.kind else None
        if limit is None:
            if cgroup.kind is None and rss > mem_kib:
                limit = "memory"
            elif cgroup.kind is None and tasks > max_tasks:
                limit = "processes"
            elif time.time() - start > timeout:
                limit = "time"
            elif watch_dirs and time.time() - last_disk > 1.0:
                last_disk = time.time()
                for d in watch_dirs:
                    used, files = _usage(d, max_files)
                    if used > disk_bytes or files > max_files:
                        limit = "disk"
        if limit:
            cgroup.kill_all()
            for q in reversed(tree):
                try:
                    os.kill(q, signal.SIGKILL)
                except OSError:
                    pass
        time.sleep(0.2)
    p.returncode = os.waitstatus_to_exitcode(status)
    th.join(10)
    limit = limit or cgroup.limit_hit()
    cpu_used = ru.ru_utime + ru.ru_stime
    if limit is None and cpu_limit is not None and p.returncode != 0 and cpu_used >= cpu_limit - 1:
        limit = "cpu"
    peak_cg = cgroup.peak_kib()
    return {"exit": p.returncode, "output": buf.decode("utf-8", "replace"), "seconds": round(time.time() - start, 1),
            "peak_rss_kib": peak_cg if peak_cg is not None else max(peak, ru.ru_maxrss), "limit": limit,
            "cgroup": cgroup.kind, "cpu_seconds": round(cpu_used, 1)}


SYSTEM_RO = ["/lib", "/lib64", "/usr/lib", "/usr/lib64"]
SANDBOX_BINS = ["/usr/bin/prlimit", "/usr/bin/setpriv"]


def sandboxed(args, argv, read=(), read_exec=(), write=(), env=(), timeout=600, cwd=None, read_proc=False):
    """Run argv in the sandbox. The process sees a root of its own: a tmpfs
    holding bind mounts of the listed paths (at their usual places), the
    system libraries, /dev/null, /dev/urandom, a read-only /proc, and empty
    /tmp and /run; nothing else of the host's file system exists for it.
    Inside, landrun adds Landlock rules for the same paths. With cwd, the
    process starts in that folder (through /usr/bin/env, run before landrun).
    With read_proc, Landlock lets it read the sandbox's own /proc (a fresh,
    read-only one for its PID namespace), which a nested landrun needs."""
    lr = [args.landrun, "--ldd", "--add-exec"]
    for p in read_exec:
        lr += ["--rox", p]
    for p in read:
        lr += ["--ro", p]
    for p in write:
        lr += ["--rw", p]
    lr += ["--ro", "/dev/urandom", "--rw", "/dev/null"]
    if read_proc:
        lr += ["--ro", "/proc"]
    for k, v in list(env) + [("LEAN_SYSROOT", args.toolchain)]:
        lr += ["--env", "%s=%s" % (k, v)]
    root = os.path.join(args.work, "sandbox-roots", uuid.uuid4().hex[:12])
    os.makedirs(root)
    binds = [(p, "ro,nosuid,nodev") for p in SYSTEM_RO if os.path.exists(p)]
    binds += [(p, "ro,nosuid,nodev") for p in SANDBOX_BINS + [args.landrun] + (["/usr/bin/env"] if cwd else [])]
    binds += [(p, "ro,nosuid,nodev") for p in read_exec if p not in SANDBOX_BINS + [args.landrun]]
    # A folder to read that lies inside one to run from is visible already,
    # and a noexec mount over it would stop libraries there from loading.
    inside = lambda p, ds: any(p == d or p.startswith(d.rstrip(os.sep) + os.sep) for d in ds)
    binds += [(p, "ro,nosuid,nodev,noexec") for p in read if not inside(p, read_exec)]
    binds += [(p, "nosuid,nodev,noexec") for p in write]
    # Parents before the paths inside them.
    binds.sort(key=lambda b: (b[0].count(os.sep), b[0]))
    q = shlex.quote
    cg = Cgroup(args.memory_mib << 20, args.max_procs)
    steps = cg.join_command() + [
        "mount -t tmpfs -o nosuid,nodev,noexec,mode=755,size=64m tmpfs %s" % q(root),
        # Empty /tmp and /run first, so that listed folders under them are
        # mounted on top and stay visible.
        "mkdir -p %s/proc %s/tmp %s/run" % (q(root), q(root), q(root)),
        "mount -t tmpfs -o nosuid,nodev,noexec,mode=755,size=16m tmpfs %s/tmp" % q(root),
        "mount -t tmpfs -o nosuid,nodev,noexec,mode=755,size=1m tmpfs %s/run" % q(root)]
    for p, mode in binds:
        t = root + p
        if os.path.isdir(p):
            steps.append("mkdir -p %s" % q(t))
        else:
            steps += ["mkdir -p %s" % q(os.path.dirname(t)), "if [ ! -e %s ]; then touch %s; fi" % (q(t), q(t))]
        steps += ["mount --bind %s %s" % (q(p), q(t)), "mount -o remount,bind,%s %s" % (mode, q(t))]
    for dev in ("/dev/null", "/dev/urandom"):
        steps += ["mkdir -p %s/dev" % q(root), "touch %s%s" % (q(root), dev),
                  "mount --bind %s %s%s" % (dev, q(root), dev)]
    steps += ["mount -t proc -o ro,nosuid,nodev,noexec proc %s/proc" % q(root)]
    # The shell stays as the namespace's first process, and is not replaced:
    # dropping capabilities clears a process's parent-death signal, so the
    # one unshare's --kill-child gives it must stay on a process that keeps
    # its capabilities. When unshare dies (it dies with the grader), the shell
    # is killed, and with it every process in the namespace.
    inner = " && ".join(steps) + ' && /usr/sbin/chroot %s "$@"' % q(root)
    cpu = int(getattr(args, "cpu_factor", 4) * timeout)
    drop = ["/usr/bin/prlimit", "--core=0", "--fsize=%d" % FSIZE, "--stack=%d" % (args.tstack_kib * 1024),
            "--cpu=%d:%d" % (cpu, cpu + 5), "--",
            "/usr/bin/setpriv", "--inh-caps=-all", "--ambient-caps=-all", "--bounding-set=-all",
            "--securebits=+noroot,+noroot_locked,+no_setuid_fixup,+no_setuid_fixup_locked,+keep_caps_locked",
            "--no-new-privs", "--"]
    if cwd:
        drop += ["/usr/bin/env", "-C", cwd, "--"]
    cmd = ["setpriv", "--pdeathsig", "KILL", "--",
           "unshare", "--net", "--mount", "--pid", "--fork", "--kill-child", "--uts", "--ipc",
           "--propagation", "private", "--", "/bin/sh", "-c", inner, "sh"] + drop + lr + ["--"] + list(argv)
    try:
        result = run_limited(cmd, args, timeout, cg, watch_dirs=write, cpu_limit=cpu)
        result["output"] = scrub_paths(result["output"], args.work, write[0] if write else None,
                                       archive=getattr(args, "archive", None), toolchain=args.toolchain, synthetic=getattr(args, "synthetic_dir", None))
        return result
    finally:
        cg.close()
        try:
            os.rmdir(root)
        except OSError:
            pass


# --- Stage 5: Comparator strict check -------------------------------------

MODULE_PARTS = (".olean", ".olean.server", ".olean.private", ".ir")
STANDARD_AXIOM_NAMES = ["propext", "Quot.sound", "Classical.choice"]


class StrictCheck:
    """Comparator, run once per eligible candidate: the challenge file as the
    challenge, the candidate as the solution, the anchor as the only theorem,
    the three standard axioms permitted (design section 3, stage 5).

    Comparator builds both modules with `lake build` before it exports them.
    Here both are already compiled, each in a sandbox of its own: the
    challenge file by tools/harness_files.py, the candidate by rtelab. So
    Comparator runs, in the grader's sandbox, in a project folder with
    stand-ins for `lake`, `which` and `git` (tools/lean/Shim/): `lake build`
    succeeds without building, and Comparator's export, its comparison and its
    kernel replay then run as they always do, on the compiled modules. The
    modules are found through LEAN_PATH, with the challenge, the candidate
    and the context file in one folder for the `RoundTrip` prefix."""

    def __init__(self, args, item, farm, libs, toolchain_lib):
        self.args, self.item, self.farm, self.libs, self.toolchain_lib = args, item, farm, libs, toolchain_lib
        c = args.comparator
        self.bin = os.path.join(c, ".lake", "build", "bin", "comparator")
        self.export = os.path.join(c, ".lake", "packages", "lean4export", ".lake", "build", "bin", "lean4export")
        require(os.path.exists(self.bin) and os.path.exists(self.export),
                "Comparator is not built in %s" % c)
        self.challenge = module_olean(os.path.join(args.work, "harness-build", "lib", "lean"),
                                      "RoundTrip.Challenge." + item["id"])
        require(os.path.exists(self.challenge), "challenge file not compiled: %s" % self.challenge)
        self.context = module_olean(farm, "RoundTrip.Context." + item["id"])
        self.shim = os.path.join(args.work, "comparator-shim")
        os.makedirs(self.shim, exist_ok=True)
        for name in ("lake", "which", "git"):
            shutil.copy2(os.path.join(args.tools, "rtshim_" + name), os.path.join(self.shim, name))

    def identity(self):
        return {"comparator_sha256": sha256_bytes(open(self.bin, "rb").read()),
                "lean4export_sha256": sha256_bytes(open(self.export, "rb").read())}

    def run(self, j):
        d = os.path.join(j["grading"], "strict")
        lib, proj = os.path.join(d, "lib"), os.path.join(d, "project")
        for m, src in (("RoundTrip.Context." + self.item["id"], self.context),
                       ("RoundTrip.Challenge." + self.item["id"], self.challenge)):
            dst = module_olean(lib, m)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copy2(src, dst)
        for part in MODULE_PARTS:
            src = os.path.join(j["grading"], "Candidate" + part)
            if os.path.exists(src):
                shutil.copy2(src, os.path.join(lib, "RoundTrip", "Candidate" + part))
        os.makedirs(proj)
        with open(os.path.join(proj, "config.json"), "w") as h:
            json.dump({"challenge_module": "RoundTrip.Challenge." + self.item["id"],
                       "solution_module": CANDIDATE_MODULE, "theorem_names": [self.item["anchor"]],
                       "permitted_axioms": STANDARD_AXIOM_NAMES, "enable_nanoda": False}, h)
        a = self.args
        env = [("PATH", os.pathsep.join([self.shim, os.path.join(a.toolchain, "bin")])),
               ("LEAN_PATH", os.pathsep.join([lib, self.farm] + self.libs + [self.toolchain_lib])),
               ("COMPARATOR_LANDRUN", a.landrun), ("COMPARATOR_LEAN4EXPORT", self.export),
               ("LEAN_ABORT_ON_PANIC", "1")]
        r = sandboxed(a, [self.bin, "config.json"], read=[lib, self.farm] + self.libs,
                      read_exec=[a.toolchain, os.path.dirname(self.bin), os.path.dirname(self.export), self.shim,
                                 a.landrun],
                      write=[proj], env=env, timeout=a.check_timeout, cwd=proj, read_proc=True)
        with open(os.path.join(d, "comparator.log"), "w", encoding="utf-8") as h:
            h.write(r["output"])
        # Paths in a message name this run's folders; they are replaced so
        # that records do not depend on the run.
        out = r["output"].replace(os.path.realpath(d) + os.sep, "<check>/")
        out = out.replace(os.path.realpath(a.work) + os.sep, "<work>/")
        if r["limit"]:
            verdict = {"result": "limit", "message": r["limit"]}
        elif r["exit"] == 0 and "Your solution is okay!" in out:
            verdict = {"result": "pass", "message": "Your solution is okay!"}
        else:
            # A failing step prints its own error, then Comparator reports the
            # child's exit code; the first is the reason.
            msgs = [m.strip() for m in re.findall(r"uncaught exception: (.*)", out)]
            reasons = [m for m in msgs if not re.match(r"^Child exited with \d+$", m)]
            msg = reasons[0] if reasons else msgs[-1] if msgs else "exit code %s" % r["exit"]
            verdict = {"result": "fail", "message": msg[:500]}
        return verdict, r["seconds"]


# --- Records ----------------------------------------------------------------

STAMP = re.compile(r"^(\d+) (start|header processed|commands elaborated|export written)(?:: .*)?$")


def stamp_times(output):
    """Seconds per phase from rtelab's timing lines."""
    out, last = {}, None
    keys = {"header processed": "header_seconds", "commands elaborated": "elaboration_seconds",
            "export written": "export_seconds"}
    for line in output.splitlines():
        m = STAMP.match(line.strip())
        if not m:
            continue
        ms, what = int(m.group(1)), m.group(2)
        if last is not None and what in keys:
            out[keys[what]] = round((ms - last) / 1000.0, 1)
        last = ms
    return out


def anchor_code(anch):
    if not anch["statement_pass"]:
        return {"missing": "E4", "dropped": "E4", "kernel_rejected": "E4", "blocked": "E5"}.get(anch["status"], "E6")
    if not anch["full_pass"]:
        if anch["elaboration_status"] in ("proof stubbed", "sorry") or "sorryAx" in anch["axioms"]:
            return "E7"
        return "E8"
    return None


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def grader_version():
    h = hashlib.sha256()
    for f in GRADER_FILES:
        h.update(f.encode() + b"\0")
        h.update(open(os.path.join(ROOT, f), "rb").read())
    return h.hexdigest()[:16]


class BadOutput(Exception):
    pass


def checked_rows(check):
    """The checker's output, which comes from a trusted process, still read
    defensively: the fields used must be there with the right types."""
    rows = check.get("targets")
    if not isinstance(rows, list) or not isinstance(check.get("kernel_rejected"), list):
        raise BadOutput("checker output")
    for r in rows:
        for k, t in (("name", str), ("status", str), ("statement_pass", bool), ("kernel_pass", bool), ("axioms", list),
                     ("mathlib_modules", list), ("original_mathlib_modules", list),
                     ("elaboration_status", str), ("outcome", str), ("equiv_timeouts", int)):
            if not isinstance(r.get(k), t):
                raise BadOutput("checker row field %s" % k)
    return rows


def grade_one(rec, j, check, item, original_src, original_mathlib):
    """Fill the record of one elaborated candidate. Raises on malformed input;
    the caller turns that into E3."""
    e = j["elab"]
    rec["resources"] = dict(stamp_times(e["output"]), wall_seconds=e["seconds"], cpu_seconds=e["cpu_seconds"],
                            peak_rss_kib=e["peak_rss_kib"], limit=e["limit"], exit=e["exit"], cgroup=e["cgroup"])
    if j.get("forbidden") and not e["limit"] and e["exit"] == 0:
        rec["failure_code"] = "E2"
        rec["detail"] = "found by Lean's parser: %s" % j["forbidden"]
        return
    if e["limit"] or e["exit"] != 0 or j["copy_errors"]:
        rec["failure_code"] = "E3"
        why = {"time": "the time limit", "cpu": "the CPU-time limit", "memory": "the memory limit",
               "processes": "the task limit", "disk": "the disk limit"}.get(e["limit"])
        rec["detail"] = ("elaboration stopped at %s" % why) if why else \
            ("elaboration did not finish (exit %s)%s" % (e["exit"],
                                                        ": " + "; ".join(j["copy_errors"]) if j["copy_errors"] else ""))
        return
    code_text = j["code"]
    rec["s4"] = metrics.size_ratios(code_text, original_src)
    rec["s5a"] = metrics.import_relation(metrics.mathlib_imports(code_text), original_mathlib)
    # The elaboration's report is untrusted and only informs these flags.
    try:
        report = json.load(open(os.path.join(j["grading"], "report.json")))
        if not isinstance(report, dict) or not isinstance(report.get("messages", []), list):
            raise BadOutput("report")
        msgs = report.get("messages", [])
        rec["clean_compile"] = report.get("clean_compile") if isinstance(report.get("clean_compile"), bool) else None
        rec["errors"] = report.get("errors") if isinstance(report.get("errors"), int) else None
        rec["messages"] = [m for m in msgs[:50] if isinstance(m, dict)]
        rec["header_mismatch"] = report.get("imports") != j["imports"]
    except (ValueError, RecursionError, BadOutput, AttributeError, TypeError, OSError):
        rec["clean_compile"], rec["errors"], rec["messages"], rec["header_mismatch"] = None, None, [], None
        rec["report_unreadable"] = True
    if check is None or "error" in check:
        rec["failure_code"] = "E3"
        rec["detail"] = "the checker did not finish" if check is None else \
            "the checker failed: %s" % str(check["error"])[:500]
        return
    rows = []
    for t in checked_rows(check):
        row = dict(t)
        row["full_pass"] = bool(row["statement_pass"] and set(row["axioms"]) <= STANDARD_AXIOMS
                                and not check["kernel_rejected"])
        rows.append(row)
    rec["kernel_rejected"] = check["kernel_rejected"]
    rec["targets"] = rows
    cand_mods = sorted({m for r in rows for m in r["mathlib_modules"]})
    orig_mods = sorted({m for r in rows for m in r["original_mathlib_modules"]})
    rec["s5b_jaccard"] = metrics.jaccard(cand_mods, orig_mods)
    anch = next(r for r in rows if r["name"] == item["anchor"])
    rec["kernel_pass"] = anch["kernel_pass"]
    rec["statement_pass"] = anch["statement_pass"]
    rec["full_pass"] = anch["full_pass"]
    n = len(rows)
    rec["kernel_coverage"] = round(sum(r["kernel_pass"] for r in rows) / n, 4)
    rec["statement_coverage"] = round(sum(r["statement_pass"] for r in rows) / n, 4)
    rec["outcomes"] = {k: sum(1 for r in rows if r.get("outcome") == k) for k in ("correct", "wrong", "not_decided")}
    # The tier's time limit is the one part of the verdict that depends on
    # the machine's speed; it is counted, and the proof files the notes name
    # must have been kept.
    rec["equiv_timeouts"] = sum(r["equiv_timeouts"] for r in rows)
    rec["equiv_files_missing"] = missing_equiv_files(rows, os.path.join(j["grading"], "equiv"))
    rec["equiv_skipped"] = bool(j.get("equiv_skipped"))
    rec["full_coverage"] = round(sum(r["full_pass"] for r in rows) / n, 4)
    if "traps" in item:
        by_name = {r["name"]: r for r in rows}
        rec["traps"] = {
            k: {
                "target": tname,
                "survived": by_name[tname]["statement_pass"],
                "kernel_survived": by_name[tname]["kernel_pass"],
                "status": by_name[tname]["status"],
            }
            for k, tname in sorted(item["traps"].items())
        }
    rec["failure_code"] = anchor_code(anch)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--item", required=True)
    ap.add_argument("--candidates", nargs="+", required=True, help="files or directories of .lean or .txt files")
    ap.add_argument("--out", required=True)
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--tools", required=True, help="directory holding the rtelab and rtcheck binaries")
    ap.add_argument("--landrun", required=True)
    ap.add_argument("--work", required=True, help="working directory outside the repository")
    ap.add_argument("--timeout", type=int, default=1800, help="elaboration wall-clock limit per candidate, seconds")
    ap.add_argument("--check-timeout", type=int, default=1200, help="checker wall-clock limit per candidate, seconds")
    ap.add_argument("--cpu-factor", type=float, default=4.0,
                    help="CPU-time limit per process, as a multiple of the wall-clock limit")
    ap.add_argument("--memory-mib", type=int, default=6144)
    ap.add_argument("--max-procs", type=int, default=256, help="tasks (processes and threads) per sandbox")
    ap.add_argument("--disk-mib", type=int, default=4096, help="size of the scratch folder")
    ap.add_argument("--max-files", type=int, default=100000, help="files in the scratch folder")
    ap.add_argument("--jobs", type=int, default=1, help="candidates elaborated at once")
    ap.add_argument("--check-each", action="store_true",
                    help="check every candidate in its own checker process instead of one batch")
    ap.add_argument("--keep-scratch", action="store_true")
    ap.add_argument("--synthetic-dir", help="synthetic bundle directory produced by tools/synthetic.py")
    ap.add_argument("--comparator", help="a built Comparator checkout (the v4.33.0 tag with "
                                         "tools/comparator/v4.33.0-ports.patch), for the strict check of stage 5; "
                                         "without it the check is not run")
    args = ap.parse_args()
    for k in ("archive", "toolchain", "tools", "landrun", "work", "out"):
        setattr(args, k, os.path.abspath(getattr(args, k)))
    if args.synthetic_dir:
        args.synthetic_dir = os.path.abspath(args.synthetic_dir)
    if args.comparator:
        args.comparator = os.path.abspath(args.comparator)

    # One grader at a time per work folder: the sweep below may then remove
    # whatever a killed grader left behind.
    os.makedirs(args.work, exist_ok=True)
    lock = open(os.path.join(args.work, "grader.lock"), "w")
    import fcntl
    fcntl.flock(lock, fcntl.LOCK_EX)
    Cgroup.sweep()
    Cgroup.sweep_mounts(args.work)
    if args.synthetic_dir:
        facts = json.load(open(os.path.join(args.synthetic_dir, "source-facts.json")))
        item = next(i for i in facts["items"] if i["id"] == args.item)
        tjson_path = os.path.join(args.synthetic_dir, "targets", args.item + ".json")
        mods = {}
        orig_lib = os.path.join(args.synthetic_dir, "build", "lib", "lean")
        source_root = args.synthetic_dir
        context_path = os.path.join(args.synthetic_dir, "harness", "RoundTrip", "Context", args.item + ".lean")
        lopts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true"]
    else:
        facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
        item = next(i for i in facts["items"] if i["id"] == args.item)
        tjson_path = os.path.join(ROOT, "results", "gate-0", "targets", args.item + ".json")
        mods = project_modules(args.archive)
        orig_lib = os.path.join(args.archive, ".lake", "build", "lib", "lean")
        source_root = args.archive
        context_path = os.path.join(ROOT, "harness", "RoundTrip", "Context", args.item + ".lean")
        lopts = lean_options(args.archive, item["module"])
    farm = prepare_farm(args, item, mods)
    libs = package_libs(args.archive)
    toolchain_lib = os.path.join(args.toolchain, "lib", "lean")
    elab_read = [farm] + libs
    elab_exec = [args.toolchain, args.tools]
    require_unreachable(elab_read + elab_exec, item, source_root)
    context_imports = header(open(context_path, encoding="utf-8").read())[0]["imports"]
    opts = [o for o in lopts if o.startswith("-D")]
    heartbeats = next((int(o.split("=", 1)[1]) for o in opts if o.startswith("-DmaxHeartbeats=")), 200000)
    args.tstack_kib = next((int(o.split("=", 1)[1]) for o in lopts if o.startswith("--tstack=")), 8192)

    def module_exists(m):
        return any(os.path.exists(module_olean(lib, m)) for lib in libs)

    files = []
    for c in args.candidates:
        if os.path.isdir(c):
            files += sorted(os.path.join(c, f) for f in os.listdir(c) if f.endswith((".lean", ".txt")))
        else:
            files.append(c)

    os.makedirs(args.out, exist_ok=True)
    batch = "%s-%d" % (args.item, int(time.time() * 1000))
    grading = os.path.join(args.work, "grading", batch)
    scratch_root = os.path.join(args.work, "scratch", batch)
    os.makedirs(grading)
    os.makedirs(scratch_root)
    original_src = open(os.path.join(source_root, item["path"]), encoding="utf-8").read()
    original_mathlib = metrics.mathlib_imports(original_src)
    version = grader_version()

    records, jobs = {}, []
    for f in files:
        name = os.path.splitext(os.path.basename(f))[0]
        require(NAME_OK.match(name) is not None, "candidate file name not allowed: %s" % f)
        require(name not in records, "two candidates named %s" % name)
        raw = open(f, "rb").read()
        text = raw.decode("utf-8", "replace")
        code, truncated = extract_lean(text, f.endswith(".lean"))
        ok, fcode, detail, imports = admit(code, args.item, module_exists)
        rec = {"item": args.item, "candidate": name, "truncated": truncated, "admitted": ok,
               "failure_code": fcode, "detail": detail, "grader_version": version,
               "response_sha256": sha256_bytes(raw), "module_sha256": item["sha256"],
               "lean_sha256": sha256_bytes(code.encode("utf-8")) if code is not None else None,
               "comparator_strict": None, "kernel_pass": False, "statement_pass": False}
        records[name] = rec
        if ok:
            g = os.path.join(grading, "candidates", name)
            s = os.path.join(scratch_root, name)
            os.makedirs(g)
            os.makedirs(s)
            with open(os.path.join(g, "Candidate.lean"), "w", encoding="utf-8") as h:
                h.write(code)
            jobs.append({"name": name, "grading": g, "scratch": s, "imports": imports, "code": code})

    def elaborate(j):
        argv = [os.path.join(args.tools, "rtelab"), os.path.join(j["scratch"], "Candidate.lean"),
                CANDIDATE_MODULE, os.path.join(j["scratch"], "out")] + opts + [
                    "--tstack=%d" % args.tstack_kib, "--allow-attrs=" + ",".join(sorted(ALLOWED_ATTRS))]
        env = [("PATH", os.path.join(args.toolchain, "bin")),
               ("LEAN_PATH", os.pathsep.join([farm] + libs + [toolchain_lib])),
               ("LEAN_ABORT_ON_PANIC", "1"), ("RTELAB_TIMING", "1")]
        sm = None if args.keep_scratch else ScratchMount(j["scratch"], args.disk_mib, args.max_files)
        try:
            shutil.copy2(os.path.join(j["grading"], "Candidate.lean"), os.path.join(j["scratch"], "Candidate.lean"))
            r = sandboxed(args, argv, read=elab_read, read_exec=elab_exec, write=[j["scratch"]], env=env,
                          timeout=args.timeout)
            if sm is not None and sm.full():
                r["limit"] = r["limit"] or "disk"
            with open(os.path.join(j["grading"], "rtelab.log"), "w", encoding="utf-8") as h:
                h.write(r["output"])
            j["elab"] = r
            j["copy_errors"] = []
            j["forbidden"] = None
            if safe_copy(j["scratch"], ["out", "report.json"], os.path.join(j["grading"], "report.json"),
                         256 << 20) is None:
                try:
                    rep_ = json.load(open(os.path.join(j["grading"], "report.json")))
                    if isinstance(rep_, dict):
                        for field in ("file", "forbidden"):
                            if isinstance(rep_.get(field), str):
                                rep_[field] = scrub_paths(rep_[field], args.work, j["scratch"])
                        for msg in rep_.get("messages", []) if isinstance(rep_.get("messages"), list) else []:
                            if isinstance(msg, dict) and isinstance(msg.get("text"), str):
                                msg["text"] = scrub_paths(msg["text"], args.work, j["scratch"],
                                                          archive=args.archive, toolchain=args.toolchain, synthetic=args.synthetic_dir)
                        with open(os.path.join(j["grading"], "report.json"), "w", encoding="utf-8") as h:
                            json.dump(rep_, h, ensure_ascii=True)
                    if isinstance(rep_, dict) and isinstance(rep_.get("forbidden"), str):
                        j["forbidden"] = "%s (line %s)" % (rep_["forbidden"][:200], rep_.get("forbidden_line"))
                except (ValueError, RecursionError):
                    pass
            else:
                j["copy_errors"].append("no report")
            if j["forbidden"] is None:
                err = safe_copy(j["scratch"], ["out", "candidate.ndjson"], os.path.join(j["grading"], "candidate.ndjson"),
                                1 << 30)
                if err:
                    j["copy_errors"].append(err)
                # The compiled module, written for a file that compiles clean,
                # for the strict check; a missing part is not an error here.
                for part in MODULE_PARTS:
                    safe_copy(j["scratch"], ["out", "Candidate" + part], os.path.join(j["grading"], "Candidate" + part),
                              1 << 30)
        finally:
            if sm is not None:
                sm.close()
        if not args.keep_scratch:
            shutil.rmtree(j["scratch"], ignore_errors=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        list(ex.map(elaborate, jobs))

    # Stages 3 to 5, in one checker process for the batch; a candidate whose
    # result is missing afterwards (a crash or the limit) is checked alone.
    checkable = [j for j in jobs if not j["copy_errors"] and not j["elab"]["limit"] and j["elab"]["exit"] == 0
                 and j["forbidden"] is None]
    shutil.copy2(tjson_path, os.path.join(grading, "targets.json"))
    checks = {}

    def run_check(js, tag, equiv=True):
        out = os.path.join(grading, "checks", "out-%s" % tag)
        os.makedirs(out)
        lst = [dict({"export": os.path.join(j["grading"], "candidate.ndjson"),
                     "report": os.path.join(j["grading"], "report.json"),
                     "allowed_roots": context_imports + j["imports"][1:], "work_dir": args.work,
                     "out": os.path.join(out, j["name"] + ".json")},
                    **({"equiv_dir": os.path.join(out, "equiv-" + j["name"])} if equiv else {})) for j in js]
        list_path = os.path.join(grading, "checks", "list-%s.json" % tag)
        with open(list_path, "w") as h:
            json.dump(lst, h)
        argv = [os.path.join(args.tools, "rtcheck"), item["module"], os.path.join(grading, "targets.json"),
                list_path, "--heartbeats", str(heartbeats), "--defeq-heartbeats", str(DEFEQ_HEARTBEATS),
                "--equiv-timeout", str(EQUIV_TIMEOUT), "--equiv-attempts", str(EQUIV_ATTEMPTS),
                "--equiv-memory", str(equiv_memory_mib(args.memory_mib)), "--tstack", str(args.tstack_kib)]
        env = [("PATH", os.path.join(args.toolchain, "bin")),
               ("LEAN_PATH", os.pathsep.join([orig_lib] + libs + [toolchain_lib])),
               ("LEAN_ABORT_ON_PANIC", "1")]
        read = [orig_lib] + libs + [grading]
        sm = ScratchMount(out, args.disk_mib, args.max_files)
        try:
            r = sandboxed(args, argv, read=read, read_exec=[args.toolchain, args.tools], write=[out], env=env,
                          timeout=300 + args.check_timeout * len(js) + (equiv_check_seconds(len(js)) if equiv else 0))
            for j in js:
                # The proven-equal tier's proofs and Lean's output, kept for
                # a person to read (docs/equivalence.md); those of an earlier
                # check of this candidate are removed first.
                ed = os.path.join(out, "equiv-" + j["name"])
                shutil.rmtree(os.path.join(j["grading"], "equiv"), ignore_errors=True)
                if os.path.isdir(ed) and not os.path.islink(ed):
                    os.makedirs(os.path.join(j["grading"], "equiv"), exist_ok=True)
                    for f in sorted(os.listdir(ed)):
                        if EQUIV_FILE.match(f):
                            safe_copy(ed, [f], os.path.join(j["grading"], "equiv", f), 16 << 20)
                dst = os.path.join(j["grading"], "check.json")
                if safe_copy(out, [j["name"] + ".json"], dst, 256 << 20) is None:
                    try:
                        c = json.load(open(dst))
                        if isinstance(c, dict) and isinstance(c.get("error"), str):
                            c["error"] = scrub_paths(c["error"], args.work, out, archive=args.archive,
                                                     toolchain=args.toolchain, synthetic=args.synthetic_dir)
                            with open(dst, "w", encoding="utf-8") as h:
                                json.dump(c, h)
                        if isinstance(c, dict):
                            checks[j["name"]] = c
                    except (ValueError, RecursionError):
                        pass
        finally:
            sm.close()
        with open(os.path.join(grading, "checks", "rtcheck-%s.log" % tag), "w", encoding="utf-8") as h:
            h.write(r["output"])
        return r

    check_runs = []
    if checkable and not args.check_each:
        r = run_check(checkable, "batch")
        check_runs.append({"tag": "batch", "candidates": len(checkable), "exit": r["exit"], "limit": r["limit"],
                           "seconds": r["seconds"], "peak_rss_kib": r["peak_rss_kib"]})
    for j in checkable:
        if j["name"] not in checks or "error" in checks[j["name"]]:
            checks.pop(j["name"], None)
            r = run_check([j], "one-" + j["name"])
            check_runs.append({"tag": j["name"], "candidates": 1, "exit": r["exit"], "limit": r["limit"],
                               "seconds": r["seconds"], "peak_rss_kib": r["peak_rss_kib"]})
        # Alone it still failed: the proven-equal tier's Lean processes share
        # the sandbox's limits, so the check is run once more without the
        # tier, and the record says so.
        if j["name"] not in checks or "error" in checks[j["name"]]:
            checks.pop(j["name"], None)
            r = run_check([j], "plain-" + j["name"], equiv=False)
            j["equiv_skipped"] = True
            check_runs.append({"tag": j["name"] + " without the proven-equal tier", "candidates": 1,
                               "exit": r["exit"], "limit": r["limit"], "seconds": r["seconds"],
                               "peak_rss_kib": r["peak_rss_kib"]})

    for j in jobs:
        rec = records[j["name"]]
        try:
            grade_one(rec, j, checks.get(j["name"]), item, original_src, original_mathlib)
        except Exception as e:  # noqa: BLE001 -- one candidate's bad output must not stop the batch
            for k in ("targets", "kernel_coverage", "full_pass", "statement_coverage", "full_coverage", "s5b_jaccard"):
                rec.pop(k, None)
            rec["failure_code"] = "E3"
            rec["kernel_pass"] = rec["statement_pass"] = False
            rec["detail"] = "the grader could not read this candidate's outputs: %s" % type(e).__name__

    # Stage 5, the Comparator strict check, for a theorem anchor answered by a
    # constant whose proof is complete, in a file that compiles clean.
    anchor_kind = next((t["kind"] for t in json.load(open(tjson_path))["targets"] if t["name"] == item["anchor"]),
                       None)
    strict = None
    if args.comparator and anchor_kind == "theorem":
        strict = StrictCheck(args, item, farm, libs, toolchain_lib)
        for j in jobs:
            rec = records[j["name"]]
            anch = next((t for t in rec.get("targets", []) if t["name"] == item["anchor"]), None)
            if (rec.get("clean_compile") is True and anch and anch.get("elaboration_status") == "clean"
                    and anch.get("candidate") == item["anchor"]
                    and os.path.exists(os.path.join(j["grading"], "Candidate.olean"))):
                rec["comparator_strict"], seconds = strict.run(j)
                rec.setdefault("resources", {})["comparator_seconds"] = seconds

    if not args.keep_scratch:
        shutil.rmtree(scratch_root, ignore_errors=True)
    with open(os.path.join(args.out, "records.jsonl"), "w", encoding="ascii") as g:
        for k in sorted(records):
            try:
                line = json.dumps(records[k], sort_keys=True, ensure_ascii=True)
            except (TypeError, ValueError, RecursionError):
                line = json.dumps({"item": args.item, "candidate": k, "failure_code": "E3",
                                   "detail": "the record could not be written"}, sort_keys=True)
            g.write(line + "\n")
    run = {"item": args.item, "batch": batch, "grader_version": version, "candidates": len(records),
           "elaborated": len(jobs), "check_runs": check_runs, "heartbeats": heartbeats,
           "defeq_heartbeats": DEFEQ_HEARTBEATS, "tstack_kib": args.tstack_kib,
           "equiv": {"attempts": EQUIV_ATTEMPTS, "strategies": EQUIV_STRATEGIES,
                     "strategy_idle_seconds": EQUIV_TIMEOUT,
                     "wall_seconds_per_score": EQUIV_ATTEMPTS * EQUIV_TIMEOUT, "memory_mib": equiv_memory_mib(args.memory_mib)},
           "comparator": strict.identity() if strict else None,
           "limits": {"elaboration_seconds": args.timeout, "check_seconds_per_candidate": args.check_timeout,
                      "cpu_factor": args.cpu_factor,
                      "memory_mib": args.memory_mib, "tasks": args.max_procs, "disk_mib": args.disk_mib,
                      "files": args.max_files}}
    with open(os.path.join(args.out, "run.json"), "w", encoding="utf-8") as g:
        json.dump(run, g, indent=2, sort_keys=True)
        g.write("\n")
    print(json.dumps({"item": args.item, "batch": batch, "check_runs": check_runs}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
