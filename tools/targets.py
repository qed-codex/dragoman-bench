"""Gate 0, step 3: target declarations of each item, from the compiled environment.

For each item whose module has been built, runs the compiled lister
(tools/lean, binary `listdecls`) in the archive's build environment and
writes:
- results/gate-0/decls/<ID>.jsonl: every constant the module adds, with the
  facts the lister reports (for audit);
- results/gate-0/targets/<ID>.json: the targets, in source order.

A target is a declaration that the module's author wrote. Constants are
excluded if they have an internal name (a component starting with "_", such
as _proof_1; for a private declaration this is judged on its user name), a
reserved name (equation lemmas such as f.eq_1, congr_simp lemmas), are a
projection, auxiliary recursor or no-confusion constant, a constructor or a
recursor, or have no declaration range in the module's source. Matchers
(f.match_1) and similar compiler-made constants carry no range, which is what
excludes them; the lister's matcher flag needs environment extensions and is
not relied on. Constants made by a `deriving` clause or command (instances
and their helpers), by a notation or syntax command, or with a type (a
parent instance of a class) are recorded separately, not as targets. Every
other constant must sit on a source line (after any attribute-only lines)
whose declaration keyword and name declare it; an instance line with no name,
or with options such as (priority := n) before the name, is accepted only for
a constant that is registered as an instance. The kind is the keyword on
that line, which must agree with the compiled kind.

The target and private counts are checked against the design's figures for
the item, and every declaration line in the source must belong to a target or
a private declaration.

Usage:
    python3 tools/targets.py --archive PATH --toolchain PATH --listdecls PATH [--items M03 M06 ...]
"""

import argparse
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
from source_facts import DECL_LINE, require  # noqa: E402

DERIVING_LINE = re.compile(r"^\s*deriving\b")
ATTRIBUTE_ONLY = re.compile(r"^\s*@\[[^\]]*\]\s*$")
NOTATION_LINE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:scoped(?:\[[^\]]*\])?|local)\s+)?(?:@\[[^\]]*\]\s*)*"
                           r"(?:notation3|notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|"
                           r"elab|elab_rules|declare_syntax_cat)\b")
TYPE_KEYWORDS = ("structure", "inductive", "class", "class inductive")

COMPILED_KIND_OK = {
    "theorem": {"theorem"}, "lemma": {"theorem"},
    "def": {"def", "opaque"}, "abbrev": {"def"},
    "instance": {"def", "theorem"},
    "structure": {"inductive"}, "class": {"inductive", "def"}, "class inductive": {"inductive"},
    "inductive": {"inductive"}, "opaque": {"opaque"},
}
GENERATED = ("internal", "reserved", "projection", "aux_recursor", "no_confusion", "matcher")


def extract_targets(rows, src_lines):
    """Split one module's constants into targets and private declarations.

    rows: the lister's records for the module; src_lines: its source lines.
    Returns (targets, private, problems, derived), each target a dict with
    name, kind, line, end_line and level_params, in source order."""
    targets, private, problems, derived = [], [], [], []
    for r in rows:
        # A private declaration's stored name is mangled (it starts with
        # _private), so whether it is generated is judged on its user name.
        user = r.get("user_name", r["name"])
        internal = any(c.startswith("_") for c in user.split(".")) if r["private"] else r["internal"]
        if internal or any(r[g] for g in GENERATED if g != "internal") or r["kind"] in ("ctor", "rec") \
                or not r["has_range"]:
            continue
        line_no = r["line"]
        line_text = src_lines[line_no - 1] if line_no >= 1 else ""
        # An attribute on its own line starts the declaration's range; the
        # keyword is on a following line.
        while ATTRIBUTE_ONLY.match(line_text) and line_no < len(src_lines):
            line_no += 1
            line_text = src_lines[line_no - 1]
        if DERIVING_LINE.match(line_text):
            # A `deriving` clause on its own line, or a `deriving instance`
            # command: instances and their helpers made by a deriving handler.
            derived.append({"name": r["name"], "line": r["line"], "why": "deriving"})
            continue
        if NOTATION_LINE.match(line_text):
            # Constants a notation or syntax command creates.
            derived.append({"name": r["name"], "line": r["line"], "why": "notation or syntax command"})
            continue
        m = DECL_LINE.match(line_text)
        if not m:
            problems.append("no declaration keyword on line %d for %s" % (r["line"], r["name"]))
            continue
        keyword, declared = " ".join(m.group(1).split()), m.group(2).rstrip(".")
        named_here = bool(declared) and (
            user == declared or user.endswith("." + declared)
            or (declared.startswith("_root_.") and user == declared[len("_root_."):]))
        if not named_here:
            parts = user.split(".")
            helper_of_instance = len(parts) > 1 and parts[-2].startswith("inst")
            if keyword in TYPE_KEYWORDS and (r["instance"] or helper_of_instance):
                # Made with the type: an instance from a `deriving` clause on
                # the declaration line, a deriving handler's helper (such as
                # instBEqT.beq), or a parent instance of a class.
                derived.append({"name": r["name"], "line": r["line"], "why": "generated with the type"})
                continue
            # An instance may be unnamed in the source; the line then shows
            # a type, not a name, and Lean generates the name. Accept that only
            # for a constant registered as an instance.
            if not (keyword == "instance" and not declared and r["instance"]):
                problems.append("line %d declares %s, not %s" % (r["line"], declared or "(no name)", user))
                continue
        if r["kind"] not in COMPILED_KIND_OK[keyword]:
            problems.append("%s: keyword %s but compiled kind %s" % (r["name"], keyword, r["kind"]))
        kind = {"lemma": "theorem", "class inductive": "class"}.get(keyword, keyword)
        entry = {"name": r["name"], "user_name": user, "kind": kind,
                 "compiled_kind": r["kind"], "line": r["line"], "keyword_line": line_no, "column": r["column"],
                 "end_line": r.get("end_line"), "end_column": r.get("end_column"),
                 "level_params": r["level_params"]}
        if "signature" in r:
            entry["signature"] = r["signature"]
        (private if r["private"] else targets).append(entry)

    claimed = {t["keyword_line"] for t in targets} | {p["keyword_line"] for p in private}
    for n, line in enumerate(src_lines, start=1):
        if DECL_LINE.match(line) and n not in claimed:
            problems.append("source line %d declares something that is neither a target nor private: %s"
                            % (n, line.strip()[:120]))
    return targets, private, problems, derived


def olean_path(archive, module):
    return os.path.join(archive, ".lake", "build", "lib", "lean", *module.split(".")) + ".olean"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--listdecls", required=True, help="path to the compiled listdecls binary")
    ap.add_argument("--items", nargs="*", help="item IDs; default: every item whose module is built")
    args = ap.parse_args()

    facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
    cfg = json.load(open(os.path.join(ROOT, "config", "items.json")))
    expected = {i["id"]: i["expected"] for i in cfg["items"]}
    items = {i["id"]: i for i in facts["items"]}
    wanted = args.items or [i for i in items if os.path.exists(olean_path(args.archive, items[i]["module"]))]
    for i in wanted:
        require(i in items, "unknown item %s" % i)
        require(os.path.exists(olean_path(args.archive, items[i]["module"])), "%s is not built yet" % i)

    env = dict(os.environ)
    env["PATH"] = os.path.join(os.path.abspath(args.toolchain), "bin") + os.pathsep + env["PATH"]
    modules = [items[i]["module"] for i in wanted]
    proc = subprocess.run(["lake", "env", os.path.abspath(args.listdecls)] + modules,
                          cwd=args.archive, env=env, capture_output=True, text=True)
    require(proc.returncode == 0, "listdecls failed: %s" % proc.stderr[-2000:])
    rows = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]

    os.makedirs(os.path.join(ROOT, "results", "gate-0", "decls"), exist_ok=True)
    os.makedirs(os.path.join(ROOT, "results", "gate-0", "targets"), exist_ok=True)
    summary = []
    all_ok = True
    for item_id in wanted:
        it = items[item_id]
        mine = [r for r in rows if r["module"] == it["module"]]
        with open(os.path.join(ROOT, "results", "gate-0", "decls", item_id + ".jsonl"), "w", encoding="utf-8") as f:
            for r in mine:
                f.write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")

        src_lines = open(os.path.join(args.archive, it["path"]), encoding="utf-8").read().split("\n")
        targets, private, problems, derived = extract_targets(mine, src_lines)

        exp = expected[item_id]
        checks = {
            "public_declarations": len(targets) == exp["public_declarations"],
            "private_declarations": len(private) == exp["private_declarations"],
            "anchor_is_a_target": any(t["name"] == it["anchor"] for t in targets),
            "no_problems": not problems,
        }
        ok = all(checks.values())
        all_ok = all_ok and ok
        for n, t in enumerate(targets, start=1):
            t["label"] = "D%d" % n
        out = {"item": item_id, "module": it["module"], "targets": targets,
               "private": private, "generated": derived, "problems": problems, "checks": checks,
               "expected": {"public_declarations": exp["public_declarations"],
                            "private_declarations": exp["private_declarations"]}}
        with open(os.path.join(ROOT, "results", "gate-0", "targets", item_id + ".json"), "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2, sort_keys=True, ensure_ascii=False)
            f.write("\n")
        kinds = {}
        for t in targets:
            kinds[t["kind"]] = kinds.get(t["kind"], 0) + 1
        summary.append((item_id, len(mine), len(targets), exp["public_declarations"], len(private), kinds, ok, problems))

    for s in summary:
        print("%s: %d constants, %d targets (design %d), %d private, %s, %s" % (
            s[0], s[1], s[2], s[3], s[4], json.dumps(s[5], sort_keys=True), "pass" if s[6] else "FAIL"))
        for p in s[7][:10]:
            print("   ", p)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
