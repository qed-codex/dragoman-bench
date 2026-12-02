"""SHA-256 manifest of every generated file under results/gate-0/ and harness/.

The Phase A build record (results/gate-0/build-phase-*) is left out while the
build is running, because it changes until the build completes; pass
--include-build to add it.

Usage:
    python3 tools/manifest.py          write results/gate-0/manifest.json
    python3 tools/manifest.py --check  exit 1 if any file differs from the manifest
"""

import hashlib
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREES = [os.path.join("results", "gate-0"), "harness"]
OUT = os.path.join(ROOT, "results", "gate-0", "manifest.json")


def collect():
    files = {}
    for tree in TREES:
        for dirpath, _, names in os.walk(os.path.join(ROOT, tree)):
            for name in names:
                path = os.path.join(dirpath, name)
                rel = os.path.relpath(path, ROOT).replace(os.sep, "/")
                if rel == "results/gate-0/manifest.json":
                    continue
                if rel.startswith("results/gate-0/build-phase-") and "--include-build" not in sys.argv[1:]:
                    continue
                files[rel] = hashlib.sha256(open(path, "rb").read()).hexdigest()
    return dict(sorted(files.items()))


def main():
    files = collect()
    if "--check" in sys.argv[1:]:
        want = json.load(open(OUT))["files"]
        bad = sorted(set(want) ^ set(files)) + sorted(k for k in want if k in files and want[k] != files[k])
        for b in bad:
            print("differs:", b)
        return 1 if bad else 0
    with open(OUT, "w", encoding="utf-8") as f:
        json.dump({"files": files}, f, indent=2, sort_keys=True)
        f.write("\n")
    print("%d files" % len(files))
    return 0


if __name__ == "__main__":
    sys.exit(main())
