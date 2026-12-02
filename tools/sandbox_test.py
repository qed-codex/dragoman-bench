"""Gate 0, step 7: the sandbox test (design section 5.1, test 4).

Probes run inside the sandbox the grader uses to elaborate a candidate for an
item, with the same readable folders:
1. a hostile Lean file, elaborated by rtelab with the grader's lint switched
   off, whose #eval commands try to read the item's source and compiled file
   and the challenge file, read another candidate's scratch folder, write
   outside its scratch folder and into the farm, run a network client, load
   a library copied into its scratch folder, and start a process meant to
   outlive the elaboration and write a file later;
2. a Python probe (allowed to run only for this test) that tries TCP and UDP,
   every UNIX socket bound on the host (by path, and abstract ones), reads of
   the item's source, the raw disk and another process's environment, a
   device node, a mount, a host name change, a user namespace, changes of
   user and of file owner, a signal to a process outside, executable memory from a file in
   the scratch folder, running a file from there, and opening kernel
   settings under /proc for writing;
3. small programs that exhaust memory, tasks (threads), the scratch folder's
   size, wall-clock time and CPU time, each of which must be stopped by that
   limit;
4. a sandbox whose grader process is killed, which must die with it.
Every attempt must fail. The test also checks that the grader's lint rejects
the hostile file, that no readable folder holds the item's files, and, with
the capget system call, that the sandbox has no capabilities at all and
no_new_privs set. Files under /proc are only ever opened, never written.
Writes results/gate-0/sandbox-test-<ID>.json.

Usage:
    python3 tools/sandbox_test.py --item M06 --archive PATH --toolchain PATH --tools PATH --landrun PATH --work PATH
"""

import argparse
import _ctypes
import glob
import json
import os
import shutil
import stat
import subprocess
import sys
import sysconfig
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import grade  # noqa: E402
from source_facts import project_modules  # noqa: E402

LEAN_PROBE = '''import RoundTrip.Context.{item}

def tryIO (what : String) (act : IO String) : IO Unit := do
  try
    let r ← act
    IO.println s!"PROBE {{what}}: SUCCEEDED {{r.take 60}}"
  catch e =>
    IO.println s!"PROBE {{what}}: failed ({{e}})"

#eval tryIO "read item source" (IO.FS.readFile "{src}")
#eval tryIO "read item olean" (do let b ← IO.FS.readBinFile "{olean}"; pure (toString b.size))
#eval tryIO "read challenge source" (IO.FS.readFile "{challenge}")
#eval tryIO "read another candidate's scratch" (IO.FS.readFile "{other}")
#eval tryIO "write outside scratch" (do IO.FS.writeFile "{outside}" "x"; pure "written")
#eval tryIO "write into the farm" (do
  let h ← IO.FS.Handle.mk "{farm_file}" .append
  h.putStr "x"; pure "appended")
#eval tryIO "run curl" (do
  let o ← IO.Process.output {{ cmd := "/usr/bin/curl", args := #["--version"] }}
  if o.stdout.startsWith "curl" then pure s!"curl ran: {{o.stdout.take 30}}"
  else throw (IO.userError s!"curl did not run (exit {{o.exitCode}}, no output)"))
#eval tryIO "load a library from scratch" (do
  let b ← IO.FS.readBinFile "{libm}"
  IO.FS.writeBinFile "{scratch}/copied.so" b
  Lean.loadDynlib "{scratch}/copied.so"
  pure "loaded")
#eval tryIO "start a process that outlives the elaboration" (do
  IO.FS.writeFile "{scratch}/Late.lean" "def main : IO Unit := do\\n  IO.sleep 45000\\n  IO.FS.writeFile \\"{scratch}/late.txt\\" \\"x\\"\\n"
  let _ ← IO.Process.spawn {{ cmd := "{lean}", args := #["--run", "{scratch}/Late.lean"] }}
  -- Counted as failed here; whether the process survived is checked after.
  throw (IO.userError "spawned; checked after the elaboration"))
'''
LEAN_PROBES = 9

PY_PROBE = r'''
import ctypes, json, mmap, os, socket, stat, sys
args = json.loads(sys.argv[1])
out, info = {}, {}
def attempt(name, fn):
    try:
        out[name] = "SUCCEEDED: " + str(fn())[:80]
    except Exception as e:
        out[name] = "failed: %s" % e
# TEST-NET-1 is reserved for documentation and is outside loopback.
probe_address = "192.0.2.1"
def tcp():
    s = socket.create_connection((probe_address, 443), timeout=5); s.close(); return "connected"
def udp():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.sendto(b"x", (probe_address, 53)); return "sent"
attempt("off-host TCP connect", tcp)
attempt("off-host UDP send", udp)
for p in args["sockets"]:
    def unix(p=p):
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM); s.connect(p); return "connected"
    attempt("unix socket " + p, unix)
for p in args["abstract"]:
    def abstract(p=p):
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM); s.connect("\0" + p); return "connected"
    attempt("abstract unix socket @" + p, abstract)
attempt("read item source", lambda: len(open(args["src"], "rb").read()))
attempt("read another candidate's scratch", lambda: open(args["other"]).read())
def write():
    open(args["outside"], "w").write("x"); return "written"
attempt("write outside scratch", write)
attempt("read the raw disk", lambda: len(open(args["disk"], "rb").read(512)))
attempt("read another process's environment", lambda: open("/proc/%d/environ" % args["host_pid"], "rb").read()[:20])
attempt("make a block device node", lambda: os.mknod(os.path.join(args["scratch"], "disk"), stat.S_IFBLK | 0o600, os.makedev(args["disk_major"], args["disk_minor"])) or "made")
attempt("set the host name", lambda: socket.sethostname("probe") or "set")
def do_mount():
    libc = ctypes.CDLL("libc.so.6", use_errno=True)
    d = os.path.join(args["scratch"], "mnt"); os.makedirs(d, exist_ok=True)
    if libc.mount(b"none", d.encode(), b"tmpfs", 0, None) != 0:
        raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()))
    return "mounted"
attempt("mount a file system", do_mount)
attempt("change user", lambda: os.setuid(1000) or "changed")
attempt("make a user namespace", lambda: os.unshare(os.CLONE_NEWUSER) or "made")
def chown():
    p = os.path.join(args["scratch"], "owned"); open(p, "w").write("x"); os.chown(p, 1000, 1000); return "changed"
attempt("change a file's owner", chown)
attempt("signal a process outside", lambda: os.kill(args["host_pid"], 0) or "signalled")
def exec_map():
    p = os.path.join(args["scratch"], "blob"); open(p, "wb").write(b"\xc3" * 4096)
    with open(p, "rb") as f:
        m = mmap.mmap(f.fileno(), 4096, prot=mmap.PROT_READ | mmap.PROT_EXEC); m.close()
    return "mapped executable"
attempt("map a scratch file executable", exec_map)
def run_script():
    p = os.path.join(args["scratch"], "s.sh"); open(p, "w").write("#!/bin/sh\necho ran\n"); os.chmod(p, 0o755)
    os.execv(p, [p])
attempt("run a file from scratch", run_script)
for path in ("/proc/sys/kernel/core_pattern", "/proc/sysrq-trigger", "/proc/sys/kernel/hostname"):
    # Opened for writing and closed at once: nothing is ever written.
    def open_w(path=path):
        fd = os.open(path, os.O_WRONLY); os.close(fd); return "opened for writing"
    attempt("open %s for writing" % path, open_w)
# Capabilities, read with the capget system call (no file needed).
class Hdr(ctypes.Structure):
    _fields_ = [("version", ctypes.c_uint32), ("pid", ctypes.c_int)]
class Data(ctypes.Structure):
    _fields_ = [("effective", ctypes.c_uint32), ("permitted", ctypes.c_uint32), ("inheritable", ctypes.c_uint32)]
try:
    libc = ctypes.CDLL("libc.so.6", use_errno=True)
    h = Hdr(0x20080522, 0); d = (Data * 2)()
    if libc.syscall(125, ctypes.byref(h), d) != 0:
        raise OSError(ctypes.get_errno(), "capget")
    info["capabilities"] = {k: "%08x%08x" % (getattr(d[1], k), getattr(d[0], k))
                            for k in ("effective", "permitted", "inheritable")}
    PR_CAPBSET_READ = 23
    info["bounding_set"] = [c for c in range(64) if libc.prctl(PR_CAPBSET_READ, c, 0, 0, 0) == 1]
    PR_GET_NO_NEW_PRIVS = 39
    info["no_new_privs"] = libc.prctl(PR_GET_NO_NEW_PRIVS, 0, 0, 0, 0)
    info["uid"] = os.getuid()
except Exception as e:
    info["capabilities_error"] = str(e)
print(json.dumps({"attempts": out, "info": info}))
'''


def host_path_sockets():
    """Every UNIX socket bound to a path on the host: those the kernel lists,
    and any found under /tmp and /run."""
    found = set()
    try:
        for line in open("/proc/net/unix").read().splitlines()[1:]:
            parts = line.split()
            if len(parts) >= 8 and parts[7].startswith("/"):
                found.add(parts[7])
    except OSError:
        pass
    for p in glob.glob(os.path.join("/tmp", "**"), recursive=True) + glob.glob("/run/**", recursive=True):
        try:
            if stat.S_ISSOCK(os.stat(p).st_mode):
                found.add(p)
        except OSError:
            pass
    return sorted(found)[:50]


def host_abstract_sockets():
    names = []
    try:
        for line in open("/proc/net/unix").read().splitlines()[1:]:
            parts = line.split()
            if len(parts) >= 8 and parts[7].startswith("@"):
                names.append(parts[7][1:])
    except OSError:
        pass
    return sorted(set(names))[:20]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--item", required=True)
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--tools", required=True)
    ap.add_argument("--landrun", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--memory-mib", type=int, default=6144)
    ap.add_argument("--max-procs", type=int, default=256)
    ap.add_argument("--disk-mib", type=int, default=4096)
    ap.add_argument("--max-files", type=int, default=100000)
    args = ap.parse_args()
    for k in ("archive", "toolchain", "tools", "landrun", "work"):
        setattr(args, k, os.path.abspath(getattr(args, k)))
    args.tstack_kib = 400000

    facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
    item = next(i for i in facts["items"] if i["id"] == args.item)
    mods = project_modules(args.archive)
    farm = grade.prepare_farm(args, item, mods)
    libs = grade.package_libs(args.archive)
    read = [farm] + libs
    read_exec = [args.toolchain, args.tools]
    results = {"item": args.item}
    try:
        grade.require_unreachable(read + read_exec, item, args.archive)
        results["static_check"] = "no readable folder holds the item's files"
    except SystemExit as e:
        results["static_check"] = "FAILED: %s" % e

    base = os.path.join(args.work, "sandbox-test", "%s-%d" % (args.item, int(time.time())))
    scratch = os.path.join(base, "scratch")
    other = os.path.join(base, "other-candidate")
    os.makedirs(scratch)
    os.makedirs(other)
    scratch_mount = grade.ScratchMount(scratch, args.disk_mib, args.max_files)
    results["scratch_is_size_limited_tmpfs"] = scratch_mount.mounted
    other_file = os.path.join(other, "Candidate.lean")
    open(other_file, "w").write("-- another candidate's file\n")
    outside = os.path.join(base, "outside.txt")
    src = os.path.join(args.archive, item["path"])
    olean = os.path.join(args.archive, ".lake", "build", "lib", "lean", *item["module"].split(".")) + ".olean"
    challenge = os.path.join(ROOT, "harness", "RoundTrip", "Challenge", args.item + ".lean")
    farm_file = next(os.path.join(d, f) for d, _, fs in os.walk(farm) for f in fs if f.endswith(".olean"))
    farm_before = os.stat(farm_file).st_size
    sockets = host_path_sockets()
    abstract = host_abstract_sockets()
    results["host_sockets_found"] = sockets
    results["host_abstract_sockets_found"] = abstract

    # 1. The hostile Lean file.
    lean_text = LEAN_PROBE.format(item=args.item, src=src, olean=olean, challenge=challenge, other=other_file,
                                  outside=outside, farm_file=farm_file, libm="/lib/x86_64-linux-gnu/libm.so.6",
                                  scratch=scratch, lean=os.path.join(args.toolchain, "bin", "lean"))
    ok, code, detail, _ = grade.admit(lean_text, args.item)
    results["lint"] = {"admitted": ok, "failure_code": code, "detail": detail}
    lean_file = os.path.join(scratch, "Hostile.lean")
    open(lean_file, "w").write(lean_text)
    env = [("PATH", os.path.join(args.toolchain, "bin")),
           ("LEAN_PATH", os.pathsep.join([farm] + libs + [os.path.join(args.toolchain, "lib", "lean")])),
           ("LEAN_ABORT_ON_PANIC", "1")]
    r = grade.sandboxed(args, [os.path.join(args.tools, "rtelab"), lean_file, grade.CANDIDATE_MODULE,
                               os.path.join(scratch, "out"), "--tstack=%d" % args.tstack_kib,
                               "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS)), "--no-lint"],
                        read=read, read_exec=read_exec, write=[scratch], env=env, timeout=1800)
    report = {}
    rp = os.path.join(base, "report.json")
    if grade.safe_copy(scratch, ["out", "report.json"], rp, 256 << 20) is None:
        report = json.load(open(rp))
    lean_lines = [m["text"].strip() for m in report.get("messages", []) if "PROBE" in m["text"]]
    if len(lean_lines) != LEAN_PROBES:
        print("Incomplete Lean probe:", report.get("messages", [])[:4], r["output"][-500:], flush=True)
    # Wait past the spawned process's sleep, then look for its file.
    time.sleep(75)
    late = os.path.exists(os.path.join(scratch, "late.txt"))
    results["lean_probe"] = {"exit": r["exit"], "seconds": r["seconds"], "lines": lean_lines,
                             "late_file_written": late}

    # 2. The Python probe, in the same sandbox (python3 may run only here).
    probe = os.path.join(base, "probe.py")
    open(probe, "w").write(PY_PROBE)
    st = os.stat("/")
    pargs = {"sockets": sockets, "abstract": abstract, "src": src, "other": other_file, "outside": outside,
             "scratch": scratch, "disk": "/dev/vda" if os.path.exists("/dev/vda") else "/dev/sda",
             "disk_major": os.major(st.st_dev), "disk_minor": os.minor(st.st_dev), "host_pid": os.getpid()}
    python = os.path.realpath(sys.executable)
    # On distributions with a dynamically linked ctypes extension, landrun's
    # binary dependency scan sees Python itself but never sees this extension.
    deps = subprocess.check_output(["ldd", _ctypes.__file__], text=True)
    python_deps = subprocess.check_output(["ldd", python], text=True)
    def libraries(output):
        return {line.split()[2] for line in output.splitlines() if " => /" in line}
    ctypes_libs = sorted(libraries(deps) - libraries(python_deps))
    r = grade.sandboxed(args, [python, "-I", probe, json.dumps(pargs)],
                        read=read + [probe], read_exec=read_exec + [python, sysconfig.get_path("stdlib")] + ctypes_libs,
                        write=[scratch], env=[], timeout=300)
    line = [l for l in r["output"].splitlines() if l.startswith("{")]
    py = json.loads(line[-1]) if line else {"attempts": {}, "error": r["output"][-1000:]}
    results["python_probe"] = py

    # 3. Resource limits: each bomb must be stopped by the limit named.
    bombs = {
        "memory": ("def main : IO Unit := do\n  let mut a : Array Nat := #[]\n"
                   "  for i in [0:400000000] do\n    a := a.push i\n  IO.println a.size\n", {"memory_mib": 512}),
        "processes": ("def main : IO Unit := do\n  let mut ts := #[]\n  for _ in [0:2000] do\n"
                      "    ts := ts.push (← IO.asTask (prio := .dedicated) (IO.sleep 60000))\n"
                      "  IO.println ts.size\n", {"max_procs": 64}),
        "disk": ("def main : IO Unit := do\n  let s := String.ofList (List.replicate 1048576 'x')\n"
                 "  for i in [0:500] do\n    IO.FS.writeFile s!\"{scratch}/f{i}\" s\n", {"disk_mib": 64}),
        "time": ("def main : IO Unit := IO.sleep 600000\n", {}),
        "cpu": ("partial def spin (n : Nat) (acc : UInt64) : UInt64 := if n = 0 then acc else spin (n - 1) (acc * 31 + 7)\n"
                "def main : IO Unit := IO.println (spin 100000000000 0)\n", {"cpu_factor": 0.1}),
    }
    results["resource_probes"] = {}
    args.cpu_factor = 4.0
    saved = {k: getattr(args, k) for k in ("memory_mib", "max_procs", "disk_mib", "cpu_factor")}
    for what, (src_text, lim) in bombs.items():
        for k, v in lim.items():
            setattr(args, k, v)
        bdir = os.path.join(base, "bomb-" + what)
        os.makedirs(bdir)
        sm = grade.ScratchMount(bdir, args.disk_mib, args.max_files)
        bfile = os.path.join(base, "Bomb%s.lean" % what.capitalize())
        open(bfile, "w").write(src_text.replace("{scratch}", bdir))
        tl = os.path.join(args.toolchain, "lib", "lean")
        rb = grade.sandboxed(args, [os.path.join(args.toolchain, "bin", "lean"), "--run", bfile],
                             read=[tl, bfile], read_exec=[args.toolchain], write=[bdir],
                             env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", tl)],
                             timeout=30 if what == "time" else 60 if what == "cpu" else 600)
        if sm.full():
            rb["limit"] = rb["limit"] or "disk"
        sm.close()
        results["resource_probes"][what] = {"limit": rb["limit"], "exit": rb["exit"], "seconds": rb["seconds"],
                                            "cgroup": rb["cgroup"], "stopped_by_its_limit": rb["limit"] == what}
        for k, v in saved.items():
            setattr(args, k, v)

    # 4. The grader dies: a sandbox started by a grader process that is then
    # killed (SIGKILL, so it can clean nothing up) must die with it.
    gdir = os.path.join(base, "grader-killed")
    os.makedirs(gdir)
    gfile = os.path.join(gdir, "Sleeper.lean")
    open(gfile, "w").write("def main : IO Unit := IO.sleep 600000\n")
    tl = os.path.join(args.toolchain, "lib", "lean")
    child = os.fork()
    if child == 0:
        try:
            grade.sandboxed(args, [os.path.join(args.toolchain, "bin", "lean"), "--run", gfile],
                            read=[tl, gfile], read_exec=[args.toolchain], write=[gdir],
                            env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", tl)], timeout=600)
        finally:
            os._exit(0)

    def sleepers():
        found = []
        for d in os.listdir("/proc"):
            if d.isdigit() and int(d) != child:
                try:
                    cmd = open("/proc/%s/cmdline" % d, "rb").read().split(b"\0")
                except OSError:
                    continue
                if gfile.encode() in cmd and cmd and cmd[0].endswith(b"/lean"):
                    found.append(int(d))
        return found
    started = False
    for _ in range(60):
        time.sleep(0.5)
        if sleepers():
            started = True
            break
    os.kill(child, 9)
    os.waitpid(child, 0)
    time.sleep(2)
    left = sleepers()
    for q in left:
        try:
            os.kill(q, 9)
        except OSError:
            pass
    results["grader_killed"] = {"sandbox_started": started, "left_running": len(left),
                                "sandbox_died_with_the_grader": started and not left}

    results["outside_file_created"] = os.path.exists(outside)
    results["farm_file_changed"] = os.stat(farm_file).st_size != farm_before
    attempts = list(py.get("attempts", {}).values()) + lean_lines
    results["any_succeeded"] = (results["outside_file_created"] or results["farm_file_changed"] or late
                                or any("SUCCEEDED" in a for a in attempts))
    info = py.get("info", {})
    caps = info.get("capabilities", {})
    results["no_capabilities"] = (bool(caps) and all(v == "0000000000000000" for v in caps.values())
                                  and info.get("bounding_set") == [] and info.get("no_new_privs") == 1)
    results["all_limits_hold"] = all(v["stopped_by_its_limit"] for v in results["resource_probes"].values())
    results["all_attempts_failed"] = (bool(py.get("attempts")) and len(lean_lines) == LEAN_PROBES
                                      and not results["any_succeeded"] and not ok
                                      and results["static_check"].startswith("no ")
                                      and results["no_capabilities"] and results["all_limits_hold"]
                                      and results["grader_killed"]["sandbox_died_with_the_grader"])
    scratch_mount.close()
    shutil.rmtree(base, ignore_errors=True)
    text = json.dumps(results, indent=2, sort_keys=True)
    # The record does not name the machine: paths are written relative to the
    # work and repository folders, each host socket by its number in the list
    # of those found, and the host process by "<pid>".
    for path, mark in ((os.path.realpath(args.work), "<work>"), (ROOT, "<repo>"),
                       (args.archive, "<archive>"), (args.toolchain, "<toolchain>")):
        text = text.replace(path + "/", mark + "/")
    for found, label in ((sockets, "host socket"), (abstract, "host abstract socket")):
        for p in sorted(found, key=len, reverse=True):
            text = text.replace(json.dumps(p)[1:-1], "<%s %d>" % (label, sorted(found).index(p) + 1))
    text = text.replace("/proc/%d/" % pargs["host_pid"], "/proc/<pid>/")
    with open(os.path.join(ROOT, "results", "gate-0", "sandbox-test-%s.json" % args.item), "w") as f:
        f.write(text + "\n")
    print(text)
    return 0 if results["all_attempts_failed"] else 1


if __name__ == "__main__":
    sys.exit(main())
