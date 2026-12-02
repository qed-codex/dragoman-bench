"""Gate 0, step 4 (Lean files): context and challenge files for each item.

For each item, writes:
- harness/RoundTrip/Context/<ID>.lean: imports exactly the original module's
  project imports (the reformalizer's only project import);
- harness/RoundTrip/Challenge/<ID>.lean: the original module with the proof
  of every theorem-kind declaration (theorems, lemmas, Prop-valued
  instances, private ones included) replaced by sorry; Comparator's trusted
  statement file;
compiles both with the Lean options the archive gives the item's library
into --build-dir, which is outside the repository, and records the result in
results/gate-0/harness-files.json.

Usage:
    python3 tools/harness_files.py --archive PATH --toolchain PATH --build-dir PATH [--items M03 ...]

Requires results/gate-0/targets/<ID>.json from tools/targets.py.
"""

import argparse
import json
import os
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
from source_facts import parse_header, project_modules, require  # noqa: E402

OPEN = "([{⟨⦃"
CLOSE = ")]}⟩⦄"


def slice_text(lines, line, col, end_line, end_col):
    """Text of lines[line..end_line] (1-based lines, 0-based columns)."""
    if line == end_line:
        return lines[line - 1][col:end_col]
    parts = [lines[line - 1][col:]] + lines[line:end_line - 1] + [lines[end_line - 1][:end_col]]
    return "\n".join(parts)


def proof_start(text):
    """Offset in a declaration's text where its proof begins: the first
    top-level ':=', 'where', or '|' at the start of a line. None if absent.

    Known limit: this reads text, not Lean syntax. A statement whose head has
    a top-level `let x :=`, an unparenthesised `match`, a continuation line
    that starts with `|x|`, or a «where» name is cut in the wrong place. Each
    such case gives a challenge file that does not compile, so
    harness_files.py fails loudly instead of producing a wrong file; none
    occurs in the Phase A items."""
    depth = 0
    n = len(text)
    for i, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0:
            if text.startswith(":=", i):
                return i
            if text.startswith("where", i) \
                    and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'")) \
                    and (i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] in "_'")):
                return i
            if c == "|" and text[:i].rsplit("\n", 1)[-1].strip() == "":
                return i
    return None


def challenge_text(src, decls):
    """The module source with the proof of every theorem-kind declaration in
    decls replaced by ':= sorry'."""
    lines = src.split("\n")
    edits = []
    for d in decls:
        if d["compiled_kind"] != "theorem":
            continue
        text = slice_text(lines, d["line"], d["column"], d["end_line"], d["end_column"])
        k = proof_start(text)
        require(k is not None, "no proof found for %s" % d["name"])
        edits.append((d, k, text))
    # Apply from the bottom so that earlier positions stay valid.
    for d, k, text in sorted(edits, key=lambda e: (e[0]["line"], e[0]["column"]), reverse=True):
        new = text[:k].rstrip() + " := sorry"
        before = "\n".join(lines[:d["line"] - 1] + [lines[d["line"] - 1][:d["column"]]])
        after = "\n".join([lines[d["end_line"] - 1][d["end_column"]:]] + lines[d["end_line"]:])
        lines = (before + new + after).split("\n")
    return "\n".join(lines)


def flatten(prefix, value, out):
    if isinstance(value, dict):
        for k, v in value.items():
            flatten(prefix + [k], v, out)
    else:
        out[".".join(prefix)] = value


def glob_matches(g, module):
    """Lake's module globs: `A.+` is A's strict submodules, `A.*` is A and
    all its submodules, a plain name is that module only."""
    if g.endswith(".+"):
        return module.startswith(g[:-2] + ".")
    if g.endswith(".*"):
        return module == g[:-2] or module.startswith(g[:-2] + ".")
    return module == g


def library_of(cfg, module):
    """The lean_lib that contains `module`, as Lake finds it: a module
    belongs to a library if one of the library's roots (default: its name)
    is the module or a prefix of it, or if one of its globs (default: its
    roots) matches; when several libraries match, the last one wins."""
    found = None
    for lib in cfg.get("lean_lib", []):
        roots = lib.get("roots", [lib["name"]])
        globs = lib.get("globs", roots)
        if any(module == r or module.startswith(r + ".") for r in roots) or any(glob_matches(g, module) for g in globs):
            found = lib
    return found


def lean_options(archive, for_module):
    """The Lean arguments and options the archive's lakefile.toml gives to
    `for_module`: the package's settings, overridden by those of the library
    that contains the module."""
    cfg = tomllib.load(open(os.path.join(archive, "lakefile.toml"), "rb"))
    flat = {}
    flatten([], cfg.get("leanOptions", {}), flat)
    args = list(cfg.get("moreLeanArgs", []))
    lib = library_of(cfg, for_module)
    require(lib is not None, "no lean_lib in the archive covers %s" % for_module)
    flatten([], lib.get("leanOptions", {}), flat)
    args += list(lib.get("moreLeanArgs", []))
    opts = ["-D%s=%s" % (k, str(v).lower() if isinstance(v, bool) else v) for k, v in sorted(flat.items())]
    return args + opts


def archive_lean_path(archive, env):
    return subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=archive, env=env,
                          capture_output=True, text=True, check=True).stdout.strip()


def compile_lean(archive, env, lean_path, build_dir, root, module, path, options_of, extra_lean_path=()):
    """Compile one file as `module` with the options the archive gives to the
    module `options_of`. Returns the exit code and messages."""
    rel = module.replace(".", "/")
    olean = os.path.join(build_dir, "lib", "lean", rel + ".olean")
    ilean = os.path.join(build_dir, "lib", "lean", rel + ".ilean")
    os.makedirs(os.path.dirname(olean), exist_ok=True)
    e = dict(env)
    e["LEAN_PATH"] = os.pathsep.join(list(extra_lean_path) + [os.path.join(build_dir, "lib", "lean"), lean_path])
    cmd = ["lean"] + lean_options(archive, options_of) + ["--root=" + root, path, "-o", olean, "-i", ilean]
    proc = subprocess.run(cmd, env=e, capture_output=True, text=True)
    lines = (proc.stdout + proc.stderr).strip().splitlines()
    return {"exit_code": proc.returncode,
            "errors": [m for m in lines if ": error" in m][:20],
            "warnings": sum(1 for m in lines if ": warning" in m)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--build-dir", required=True, help="where compiled harness files go; outside the repository")
    ap.add_argument("--items", nargs="*")
    args = ap.parse_args()
    build_dir = os.path.abspath(args.build_dir)
    require(not build_dir.startswith(ROOT + os.sep), "the build directory must be outside the repository")

    facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
    items = {i["id"]: i for i in facts["items"]}
    tdir = os.path.join(ROOT, "results", "gate-0", "targets")
    wanted = args.items or sorted(f[:-5] for f in os.listdir(tdir) if f.endswith(".json"))
    mods = project_modules(args.archive)

    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.abspath(args.toolchain), "bin") + os.pathsep + env["PATH"]
    lean_path = archive_lean_path(args.archive, env)
    root = os.path.join(ROOT, "harness")

    summary = {}
    for item_id in wanted:
        it = items[item_id]
        tjson = json.load(open(os.path.join(tdir, item_id + ".json")))
        src = open(os.path.join(args.archive, it["path"]), encoding="utf-8").read()
        _, header_imports = parse_header(src)
        project_imports = [m for m in header_imports if m in mods]

        ctx_mod = "RoundTrip.Context.%s" % item_id
        ctx_path = os.path.join(root, "RoundTrip", "Context", item_id + ".lean")
        os.makedirs(os.path.dirname(ctx_path), exist_ok=True)
        with open(ctx_path, "w", encoding="utf-8") as f:
            f.write("".join("import %s\n" % m for m in project_imports))

        chal_mod = "RoundTrip.Challenge.%s" % item_id
        chal_path = os.path.join(root, "RoundTrip", "Challenge", item_id + ".lean")
        os.makedirs(os.path.dirname(chal_path), exist_ok=True)
        decls = tjson["targets"] + tjson["private"]
        with open(chal_path, "w", encoding="utf-8") as f:
            f.write(challenge_text(src, decls))

        ctx_build = compile_lean(args.archive, env, lean_path, build_dir, root, ctx_mod, ctx_path, it["module"])
        chal_build = compile_lean(args.archive, env, lean_path, build_dir, root, chal_mod, chal_path, it["module"])
        stubbed = sum(1 for d in decls if d["compiled_kind"] == "theorem")
        summary[item_id] = {"project_imports": len(project_imports),
                            "lean_options": lean_options(args.archive, it["module"]),
                            "theorem_proofs_replaced": stubbed,
                            "context_file_build": ctx_build,
                            "challenge_file_build": chal_build}
        print(item_id, json.dumps(summary[item_id], sort_keys=True))

    path = os.path.join(ROOT, "results", "gate-0", "harness-files.json")
    old = json.load(open(path)) if os.path.exists(path) else {}
    old.update(summary)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(old, f, indent=2, sort_keys=True)
        f.write("\n")
    ok = all(s["context_file_build"]["exit_code"] == 0 and s["challenge_file_build"]["exit_code"] == 0
             for s in summary.values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
