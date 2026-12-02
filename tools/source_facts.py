"""Gate 0, step 1: source facts for the ten items, without building anything.

Reads a checkout of the proof archive and a checkout of Rosetta, both at the
commits in config/pins.json, and writes results/gate-0/source-facts.json and
results/gate-0/source-facts.md.

Usage:
    python3 tools/source_facts.py --archive PATH --rosetta PATH

What it checks, for each item in config/items.json:
- the spine row for the item's rank names a file with the expected file name,
  an anchor with the expected short name, and the expected kind;
- the file's SHA-256, line count (newline bytes) and byte count against
  Rosetta's inventory, and lines against the design;
- the anchor's declaration line, found in the source by its declaration
  keyword and name, against the spine and the design;
- the project import closure (project modules the item imports, directly or
  not, the item itself excluded) against the design, computed from the
  archive's own import headers and again from Rosetta's import table.
It also checks the corpus totals and the four phase unions; that both
checkouts are at their pinned commits, with no modified or extra files under
the archive's src/ or anywhere in the Rosetta checkout; and that every
project module's imports, read from its header, equal Rosetta's import table,
both in full and restricted to project modules.

Every check is explicit and makes the script exit with status 1; none relies
on assert, so running Python with -O does not disable them.
"""

import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# A declaration line: optional attributes and modifiers, a keyword, and the
# declared name. The name is empty for an anonymous instance
# ("instance : C x") or one with options ("instance (priority := 10) : C x").
#
# A header import line. The archive uses only the plain form; the newer forms
# are accepted so that a later archive is not silently misread.
IMPORT_LINE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")

DECL_LINE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|public|scoped|local|meta)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class\s+inductive|class|instance|inductive|opaque)\b\s*"
    r"([^\s:({\[]*)")

KIND_OF_KEYWORD = {"theorem": "theorem", "lemma": "theorem", "def": "def", "abbrev": "abbrev",
                   "class inductive": "class",
                   "structure": "structure", "class": "class", "instance": "instance",
                   "inductive": "inductive", "opaque": "opaque"}


def require(condition, message):
    if not condition:
        print("check failed: %s" % message, file=sys.stderr)
        sys.exit(1)


def git(path, *args):
    out = subprocess.run(["git", "-C", path] + list(args), check=True,
                         capture_output=True, text=True)
    return out.stdout


def module_of(rel_path):
    require(rel_path.startswith("src/") and rel_path.endswith(".lean"), "unexpected path %s" % rel_path)
    return rel_path[len("src/"):-len(".lean")].replace("/", ".")


def project_modules(archive):
    """Map module name to path for every .lean file under src/."""
    mods = {}
    src = os.path.join(archive, "src")
    for dirpath, _, files in os.walk(src):
        for name in files:
            if name.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, name), archive)
                rel = rel.replace(os.sep, "/")
                mods[module_of(rel)] = rel
    return mods


def strip_comments(line, depth):
    """Remove comments from one line. depth is the block-comment nesting depth
    at the start of the line; returns (text, depth at end of line)."""
    out = []
    i = 0
    while i < len(line):
        if depth > 0:
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif line.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif line.startswith("/-", i):
            depth += 1
            i += 2
        elif line.startswith("--", i):
            break
        else:
            out.append(line[i])
            i += 1
    return "".join(out), depth


def parse_header(text):
    """Imports of a Lean file, read from its header only.
    Returns (import lines, imported module names)."""
    lines = 0
    names = []
    depth = 0
    for raw in text.splitlines():
        line, depth = strip_comments(raw, depth)
        s = line.strip()
        if not s:
            continue
        if s in ("module", "prelude"):
            continue
        m = IMPORT_LINE.match(s)
        if not m:
            break
        lines += 1
        names.extend(m.group(1).split())
    return lines, names


def closure(graph, roots):
    """Project modules reachable from roots through imports. A root is
    included only if it is reachable from another root."""
    seen = set()
    stack = []
    for r in roots:
        stack.extend(graph[r])
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(graph[m])
    return seen


def find_declaration_lines(lines, full_name):
    """1-based lines that declare full_name, with the keyword's kind."""
    hits = []
    for n, raw in enumerate(lines, start=1):
        m = DECL_LINE.match(raw)
        if not m:
            continue
        declared = m.group(2).rstrip(".")
        if declared == full_name or full_name.endswith("." + declared):
            hits.append((n, KIND_OF_KEYWORD[" ".join(m.group(1).split())]))
    return hits


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--archive", required=True)
    ap.add_argument("--rosetta", required=True)
    args = ap.parse_args()

    pins = json.load(open(os.path.join(ROOT, "config", "pins.json")))
    cfg = json.load(open(os.path.join(ROOT, "config", "items.json")))

    heads = {"archive": git(args.archive, "rev-parse", "HEAD").strip(),
             "rosetta": git(args.rosetta, "rev-parse", "HEAD").strip()}
    require(heads["archive"] == pins["archive"]["commit"], "archive is not at the pinned commit: %s" % heads["archive"])
    require(heads["rosetta"] == pins["rosetta"]["commit"], "Rosetta is not at the pinned commit: %s" % heads["rosetta"])
    # Modified, deleted or extra files would change every figure below.
    dirty = {"archive_src": git(args.archive, "status", "--porcelain", "--untracked-files=all", "--", "src").splitlines(),
             "rosetta": git(args.rosetta, "status", "--porcelain", "--untracked-files=all").splitlines()}
    require(not dirty["archive_src"], "archive src/ has modified or extra files: %s" % dirty["archive_src"][:5])
    require(not dirty["rosetta"], "Rosetta checkout has modified or extra files: %s" % dirty["rosetta"][:5])

    mods = project_modules(args.archive)
    tracked = [p for p in git(args.archive, "ls-files", "-z", "--", "src").split("\0") if p.endswith(".lean")]
    require(sorted(tracked) == sorted(mods.values()), "files under src/ differ from the commit")

    # Import graph from the archive's own headers, restricted to project modules.
    src_graph = {}
    src_full = {}
    import_lines = 0
    imported_names = 0
    for mod, rel in mods.items():
        text = open(os.path.join(args.archive, rel), encoding="utf-8").read()
        n_lines, names = parse_header(text)
        import_lines += n_lines
        imported_names += len(names)
        src_graph[mod] = sorted(n for n in set(names) if n in mods)
        src_full[mod] = sorted(set(names))

    # The same graph from Rosetta's table.
    with gzip.open(os.path.join(args.rosetta, "results", "imports.json.gz"), "rt") as f:
        ros_raw = json.load(f)
    missing_in_rosetta = sorted(m for m in mods if m not in ros_raw)
    ros_graph = {m: sorted(n for n in set(ros_raw.get(m, [])) if n in mods) for m in mods}
    graph_differs = sorted(m for m in mods if src_graph[m] != ros_graph[m])
    full_differs = sorted(m for m in mods if src_full[m] != sorted(set(ros_raw.get(m, []))))

    # Rosetta inventory: module -> sha256, lines, bytes.
    with gzip.open(os.path.join(args.rosetta, "results", "inventory.tsv.gz"), "rt") as f:
        inv = {row["module"]: row for row in csv.DictReader(f, delimiter="\t")}

    # Spine rows by rank.
    with open(os.path.join(args.rosetta, "results", "spine.tsv"), encoding="utf-8") as f:
        spine = {int(row["rank"]): row for row in csv.DictReader(f, delimiter="\t")}

    items = []
    item_module = {}
    for it in cfg["items"]:
        exp = it["expected"]
        row = spine[it["spine_rank"]]
        mod, rel, anchor = row["module"], row["path"], row["anchor"]
        require(mods.get(mod) == rel, "spine path %s does not match module %s" % (rel, mod))
        data = open(os.path.join(args.archive, rel), "rb").read()
        text_lines = data.decode("utf-8").split("\n")
        spine_line = int(row["line"])
        hits = find_declaration_lines(text_lines, anchor)
        found_line = hits[0][0] if len(hits) == 1 else None
        found_kind = hits[0][1] if len(hits) == 1 else None
        cl_src = closure(src_graph, [mod])
        cl_ros = closure(ros_graph, [mod])
        found = {
            "file_name": rel.rsplit("/", 1)[-1],
            "anchor_short_name": anchor.rsplit(".", 1)[-1],
            "anchor_kind": row["kind"],
            "lines": data.count(b"\n"),
            "bytes": len(data),
            "anchor_line": found_line,
            "closure": len(cl_src),
        }
        # Declaration counts need the compiled environment and are checked by
        # tools/targets.py; every other expected value must be checked here.
        later = {"public_declarations", "private_declarations"}
        require(set(exp) - later <= set(found), "unknown expected keys: %s" % sorted(set(exp) - later - set(found)))
        checks = {k: (found[k] == v) for k, v in exp.items() if k not in later}
        sha = hashlib.sha256(data).hexdigest()
        inv_row = inv[mod]
        checks["sha256_matches_inventory"] = sha == inv_row["sha256"]
        checks["lines_match_inventory"] = found["lines"] == int(inv_row["lines"])
        checks["bytes_match_inventory"] = found["bytes"] == int(inv_row["bytes"])
        checks["anchor_declared_once_in_source"] = len(hits) == 1
        checks["anchor_line_matches_spine"] = found_line == spine_line
        checks["anchor_keyword_matches_spine_kind"] = found_kind == row["kind"]
        checks["closure_matches_rosetta_graph"] = cl_src == cl_ros
        items.append({
            "id": it["id"],
            "spine_rank": it["spine_rank"],
            "module": mod,
            "path": rel,
            "anchor": anchor,
            "anchor_kind": row["kind"],
            "spine_anchor_line": spine_line,
            "anchor_line_text": text_lines[found_line - 1].strip() if found_line else None,
            "sha256": sha,
            "found": found,
            "expected": exp,
            "checks": checks,
        })
        item_module[it["id"]] = mod

    totals = {"lines": sum(i["found"]["lines"] for i in items),
              "bytes": sum(i["found"]["bytes"] for i in items)}
    totals_ok = {k: totals[k] == v for k, v in cfg["totals_expected"].items()}

    phases = []
    for ph in cfg["phases"]:
        roots = [item_module[i] for i in ph["items"]]
        union = closure(src_graph, roots) | set(roots)
        union_ros = closure(ros_graph, roots) | set(roots)
        phases.append({
            "name": ph["name"],
            "items": ph["items"],
            "modules": len(union),
            "expected_modules": ph["expected_modules"],
            "match": len(union) == ph["expected_modules"],
            "matches_rosetta_graph": union == union_ros,
        })

    result = {
        "heads": heads,
        "archive": {
            "project_lean_files": len(mods),
            "import_lines": import_lines,
            "imported_names": imported_names,
            "modules_missing_from_rosetta_imports": len(missing_in_rosetta),
            "modules_whose_project_imports_differ_from_rosetta": len(graph_differs),
            "modules_whose_full_imports_differ_from_rosetta": len(full_differs),
        },
        "items": items,
        "totals": totals,
        "totals_expected": cfg["totals_expected"],
        "totals_match": totals_ok,
        "phases": phases,
    }
    all_ok = (all(all(i["checks"].values()) for i in items) and all(totals_ok.values())
              and all(p["match"] and p["matches_rosetta_graph"] for p in phases)
              and not missing_in_rosetta and not graph_differs and not full_differs)
    result["all_checks_pass"] = all_ok

    out_dir = os.path.join(ROOT, "results", "gate-0")
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, "source-facts.json"), "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2, sort_keys=True, ensure_ascii=False)
        f.write("\n")

    md = io.StringIO()
    md.write("# Gate 0, step 1: source facts\n\n")
    md.write("Generated by `tools/source_facts.py` from the archive at `%s` and Rosetta at `%s`. "
             "Both are at their pinned commits, with no modified or extra files under the archive's `src/` or in the Rosetta checkout.\n\n"
             % (heads["archive"], heads["rosetta"]))
    md.write("Archive: %d project `.lean` files with %d import lines in their headers (%d imported names, counted with repetition). "
             "Every project module's imports equal Rosetta's import table, in full and restricted to project modules: %s.\n\n"
             % (len(mods), import_lines, imported_names,
                "yes" if not graph_differs and not full_differs and not missing_in_rosetta else "NO"))
    md.write("| ID | Rank | File | Anchor | Lines | Bytes | Anchor line | Closure | SHA-256 vs inventory | Closure vs Rosetta graph | All checks |\n")
    md.write("|---|---:|---|---|---:|---:|---:|---:|---|---|---|\n")
    for i in items:
        md.write("| %s | %d | `%s` | %s `%s` | %d | %d | %s | %d | %s | %s | %s |\n" % (
            i["id"], i["spine_rank"], i["found"]["file_name"], i["anchor_kind"],
            i["found"]["anchor_short_name"], i["found"]["lines"], i["found"]["bytes"],
            i["found"]["anchor_line"], i["found"]["closure"],
            "match" if i["checks"]["sha256_matches_inventory"] else "DIFFERS",
            "match" if i["checks"]["closure_matches_rosetta_graph"] else "DIFFERS",
            "pass" if all(i["checks"].values()) else "FAIL"))
    md.write("\nTotals: %d lines (spec %d), %d bytes (spec %d).\n\n" % (
        totals["lines"], cfg["totals_expected"]["lines"], totals["bytes"], cfg["totals_expected"]["bytes"]))
    md.write("| Phase | Items | Project modules (union, including the items) | Spec | Match | Same with Rosetta graph |\n")
    md.write("|---|---|---:|---:|---|---|\n")
    for p in phases:
        md.write("| %s | %s | %d | %d | %s | %s |\n" % (
            p["name"], ", ".join(p["items"]), p["modules"], p["expected_modules"],
            "yes" if p["match"] else "NO", "yes" if p["matches_rosetta_graph"] else "NO"))
    md.write("\nAll checks pass: %s.\n" % ("yes" if all_ok else "NO"))
    with open(os.path.join(out_dir, "source-facts.md"), "w", encoding="utf-8") as f:
        f.write(md.getvalue())

    print(md.getvalue())
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
