"""Gate 0, step 6: Comparator's own tests and the six confirmations.

Runs Comparator's test runner (runtests.lean) on a built Comparator checkout,
first on its own test projects and then on the confirmation projects in
tools/comparator/tests/ (copied into the checkout's tests/projects/), and
writes results/gate-0/comparator.json with each test's verdict and the
message Comparator gave.

The Comparator checkout is the v4.33.0 tag (3927ad3) with
tools/comparator/v4.33.0-ports.patch applied and `lake build` and
`lake build lean4export` run.

Upstream's quot_mismatch test (added with 41a0907) predates 2312244. Without
the constants that 2312244 made primitive, lean4export aborts on its files and
the test passes before the quotient check runs. The patch adds those
constants to the test's files, and this script requires that the test now
fails at the quotient check.

Usage:
    python3 tools/comparator_checks.py --comparator PATH --toolchain PATH --landrun PATH
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONFIRMS = {
    "rt_stops_at_first_mismatch": "a run gives one verdict and stops at the first mismatch",
    "rt_local_def_rebuilt_differently": "a module-local definition the statement uses must be rebuilt identically",
    "rt_local_def_identical": "an identically rebuilt module-local definition passes",
    "rt_universe_name_differs": "universe parameter names must match",
    "rt_sorry_permitted": "sorryAx is accepted when listed in permitted_axioms",
    "rt_sorry_not_permitted": "sorryAx is rejected when not listed",
}


def run(comp, env, names):
    # One stream for both, so that each message follows the header of its test.
    p = subprocess.run(["lean", "--run", "runtests.lean"] + names, cwd=comp, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=3600)
    out = p.stdout
    tests, current = {}, None
    for line in out.splitlines():
        m = re.match(r"## Running test: (\S+)", line)
        if m:
            current = m.group(1)
            tests[current] = {"message": None}
            continue
        m = re.match(r"uncaught exception: (.*)", line)
        if m and current:
            tests[current]["message"] = m.group(1)
        # lean4export stops with a panic when a constant it must export is missing.
        m = re.match(r"PANIC at \S+ \S+: (.*)", line)
        if m and current:
            tests[current]["panic"] = m.group(1)
        m = re.match(r"[✓✗] (\S+): (PASSED|FAILED.*)", line)
        if m:
            tests.setdefault(m.group(1), {})["result"] = m.group(2)
    return p.returncode, tests


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--comparator", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--landrun", required=True)
    args = ap.parse_args()
    comp = os.path.abspath(args.comparator)
    head = subprocess.run(["git", "-C", comp, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    # The checkout must hold exactly the patch, staged on top of the tag.
    patch_path = os.path.join(ROOT, "tools", "comparator", "v4.33.0-ports.patch")
    patch = open(patch_path, "rb").read()
    staged = subprocess.run(["git", "-C", comp, "diff", "--cached"], capture_output=True).stdout
    unstaged = subprocess.run(["git", "-C", comp, "diff"], capture_output=True).stdout
    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.abspath(args.toolchain), "bin") + os.pathsep + env["PATH"]
    env["COMPARATOR_LANDRUN"] = os.path.abspath(args.landrun)
    env["COMPARATOR_LEAN4EXPORT"] = os.path.join(comp, ".lake", "packages", "lean4export", ".lake", "build", "bin", "lean4export")

    proj = os.path.join(comp, "tests", "projects")
    for d in os.listdir(proj):
        if d.startswith("rt_"):
            shutil.rmtree(os.path.join(proj, d))
    upstream = sorted(d for d in os.listdir(proj) if os.path.isdir(os.path.join(proj, d)))
    code_u, tests_u = run(comp, env, [])
    src = os.path.join(ROOT, "tools", "comparator", "tests")
    for d in sorted(os.listdir(src)):
        shutil.copytree(os.path.join(src, d), os.path.join(proj, d))
    code_c, tests_c = run(comp, env, ["rt_"])
    for d in os.listdir(proj):
        if d.startswith("rt_"):
            shutil.rmtree(os.path.join(proj, d))

    out = {"comparator_checkout_head": head,
           "patch_sha256": hashlib.sha256(patch).hexdigest(),
           "checkout_is_tag_plus_patch": staged == patch and not unstaged,
           "upstream_tests": {"exit_code": code_u, "count": len(upstream),
                              "passed": sum(1 for t in upstream if tests_u.get(t, {}).get("result") == "PASSED"),
                              "tests": {t: tests_u.get(t, {}) for t in upstream}},
           "confirmations": {k: dict(tests_c.get(k, {}), checks=v) for k, v in CONFIRMS.items()}}
    q = tests_u.get("quot_mismatch", {}).get("message") or ""
    out["quotient_check_reached"] = q.startswith(("Quotient constant mismatch on:",
                                                  "Could not find quotient constant in final kernel env:"))
    out["all_pass"] = (out["checkout_is_tag_plus_patch"]
                       and code_u == 0 and out["upstream_tests"]["passed"] == len(upstream)
                       and out["quotient_check_reached"]
                       and all(v.get("result") == "PASSED" for v in out["confirmations"].values()))
    with open(os.path.join(ROOT, "results", "gate-0", "comparator.json"), "w") as f:
        json.dump(out, f, indent=2, sort_keys=True, ensure_ascii=False)
        f.write("\n")
    print(json.dumps({"all_pass": out["all_pass"], "upstream": "%d/%d" % (out["upstream_tests"]["passed"], len(upstream))}))
    return 0 if out["all_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
