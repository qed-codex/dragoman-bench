"""Gate 0, step 2: build one phase of the archive and record what it cost.

Builds the item modules of a phase with Lake, one item at a time in order of
increasing project import closure, so that small items are ready first. Lake
builds each item's project imports before the item.

Writes, under results/gate-0/:
- build-phase-<NAME>.json: one record per attempt (item, start, wall-clock
  time, CPU time, peak memory of the largest process, exit status), the host,
  and totals;
- build-phase-<NAME>-modules.jsonl: one line per module that Lake reports as
  built, with the time Lake reports and the moment the line was read.
  Lines marked "reconstructed" were added by hand from Lake's log for
  attempts made before this runner recorded modules; their at_unix is the end
  of their attempt, not the moment they were read.

Usage:
    python3 tools/build_phase.py --archive PATH --toolchain PATH --phase A [--log FILE]

Requires results/gate-0/source-facts.json from tools/source_facts.py.

The build is resumable: if it is interrupted (the machine restarts, the
process is killed), run the same command again. An attempt that was still
running when it was cut off is marked "interrupted" on the next run, with its
end taken from its last recorded module; its CPU time and peak memory are not
known and are left empty. Totals are summed over all attempts.
"""

import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILT = re.compile(r"\[(\d+)/(\d+)\] (Built|Replayed) (\S+)(?: \(([\d.]+)(ms|s)\))?")

# Runs a command as its own child and reports that child's resource use, so
# that each attempt's peak memory is its own and not the maximum so far.
WRAPPER = r"""
import json, resource, subprocess, sys
out = sys.argv[1]
code = subprocess.call(sys.argv[2:])
r = resource.getrusage(resource.RUSAGE_CHILDREN)
json.dump({"exit_code": code, "utime": r.ru_utime, "stime": r.ru_stime, "maxrss_kib": r.ru_maxrss}, open(out, "w"))
sys.exit(code)
"""


def host_info():
    model = ""
    with open("/proc/cpuinfo") as f:
        for line in f:
            if line.startswith("model name"):
                model = line.split(":", 1)[1].strip()
                break
    mem_kib = 0
    with open("/proc/meminfo") as f:
        for line in f:
            if line.startswith("MemTotal"):
                mem_kib = int(line.split()[1])
    du = shutil.disk_usage("/")
    return {
        "cpu_model": model,
        "cpus": os.cpu_count(),
        "mem_total_kib": mem_kib,
        "disk_total_bytes": du.total,
        "os": platform.platform(),
        "kernel": platform.release(),
    }


def save(path, record):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(record, f, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, path)


def summarize(record):
    att = record["attempts"]
    done = {a["item"] for a in att if a["status"] == "complete"}
    record["complete"] = all(i in done for i in record["order"])
    record["total_wall_seconds"] = round(sum(a["wall_seconds"] or 0 for a in att), 1)
    record["total_cpu_seconds_known"] = round(sum((a["cpu_user_seconds"] or 0) + (a["cpu_system_seconds"] or 0)
                                                  for a in att), 1)
    record["attempts_without_cpu_figures"] = sum(1 for a in att if a["cpu_user_seconds"] is None)
    known = [a["peak_rss_kib_largest_process"] for a in att if a["peak_rss_kib_largest_process"] is not None]
    record["peak_rss_kib_largest_process_known"] = max(known) if known else None
    record.pop("peak_rss_kib_largest_process", None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True, help="directory containing bin/lean and bin/lake")
    ap.add_argument("--phase", required=True)
    ap.add_argument("--log", help="where to append Lake's full output")
    args = ap.parse_args()

    cfg = json.load(open(os.path.join(ROOT, "config", "items.json")))
    facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
    module_of = {i["id"]: i["module"] for i in facts["items"]}
    closure_of = {i["id"]: i["found"]["closure"] for i in facts["items"]}
    phase = next(p for p in cfg["phases"] if p["name"] == args.phase)
    order = sorted(phase["items"], key=lambda i: (closure_of[i], i))

    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.abspath(args.toolchain), "bin") + os.pathsep + env["PATH"]
    lean_version = subprocess.run(["lean", "--version"], env=env, capture_output=True,
                                  text=True, check=True).stdout.strip()

    out_dir = os.path.join(ROOT, "results", "gate-0")
    out_path = os.path.join(out_dir, "build-phase-%s.json" % args.phase)
    events_path = os.path.join(out_dir, "build-phase-%s-modules.jsonl" % args.phase)
    record = json.load(open(out_path)) if os.path.exists(out_path) else {
        "phase": args.phase, "order": order, "attempts": []}
    record["order"] = order
    record["host"] = host_info()
    record["lean_version"] = lean_version

    # Close attempts that were cut off.
    last_event = {}
    event_count = {}
    if os.path.exists(events_path):
        for line in open(events_path, encoding="utf-8"):
            e = json.loads(line)
            last_event[e["attempt"]] = max(last_event.get(e["attempt"], 0), e["at_unix"])
            event_count[e["attempt"]] = event_count.get(e["attempt"], 0) + 1
    for n, a in enumerate(record["attempts"]):
        if a["status"] == "running":
            end = last_event.get(n, a["started_unix"])
            a["status"] = "interrupted"
            a["ended_unix"] = end
            a["wall_seconds"] = round(end - a["started_unix"], 1)
            a["modules_built"] = event_count.get(n, 0)
    summarize(record)
    save(out_path, record)

    done = {a["item"] for a in record["attempts"] if a["status"] == "complete"}
    log = open(args.log, "a", encoding="utf-8") if args.log else None
    events = open(events_path, "a", encoding="utf-8")
    code = 0
    for item in order:
        if item in done:
            continue
        target = module_of[item]
        attempt_no = len(record["attempts"])
        start = time.time()
        attempt = {"item": item, "target": target, "status": "running",
                   "started_unix": round(start, 1), "ended_unix": None, "wall_seconds": None,
                   "cpu_user_seconds": None, "cpu_system_seconds": None,
                   "peak_rss_kib_largest_process": None, "exit_code": None,
                   "modules_built": 0}
        record["attempts"].append(attempt)
        save(out_path, record)
        usage_path = os.path.join(out_dir, ".usage-%d.json" % attempt_no)
        proc = subprocess.Popen([sys.executable, "-I", "-c", WRAPPER, usage_path, "lake", "build", target],
                                cwd=args.archive, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for line in proc.stdout:
            if log:
                log.write(line)
                log.flush()
            m = BUILT.search(line)
            if m and m.group(3) == "Built":
                secs = None
                if m.group(5):
                    secs = float(m.group(5)) / (1000.0 if m.group(6) == "ms" else 1.0)
                events.write(json.dumps({"attempt": attempt_no, "item": item, "module": m.group(4),
                                         "lake_seconds": secs, "at_unix": round(time.time(), 1)},
                                        sort_keys=True) + "\n")
                events.flush()
                attempt["modules_built"] += 1
        code = proc.wait()
        end = time.time()
        usage = json.load(open(usage_path))
        os.remove(usage_path)
        attempt.update({
            "status": "complete" if code == 0 else "failed",
            "ended_unix": round(end, 1),
            "wall_seconds": round(end - start, 1),
            "cpu_user_seconds": round(usage["utime"], 1),
            "cpu_system_seconds": round(usage["stime"], 1),
            "peak_rss_kib_largest_process": usage["maxrss_kib"],
            "exit_code": code,
        })
        summarize(record)
        save(out_path, record)
        print("%s: %s, wall %.1fs, built %d modules" % (item, attempt["status"], end - start,
                                                         attempt["modules_built"]), flush=True)
        if code != 0:
            break
    return code


if __name__ == "__main__":
    sys.exit(main())
