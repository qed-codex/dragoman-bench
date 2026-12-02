"""Gate 0, step 7: grader acceptance tests (design section 5.1).

For each item, builds candidates from the original module:
- identity: the original module as its own candidate;
- the mutants of the design's table, each with its expected verdict; a
  mutant that does not apply to the item is listed with the reason;
grades them twice with tools/grade.py, the first time with one checker
process for the batch and the second with one checker process per candidate,
and checks every verdict and that the two runs give identical records
(resource figures excluded). With --comparator, for a theorem anchor, the
identity must also pass the Comparator strict check, a candidate whose proof
of the anchor is not complete must not be checked, and no Comparator pass may
coincide with a checker mismatch. Writes results/gate-0/acceptance/<ID>.json.

The checker's rules on a synthetic module are tested in
tools/checker_selftest.py, the lint in tools/admission_test.py, and the
sandbox (a hostile file run with the lint off) in tools/sandbox_test.py.

Usage:
    python3 tools/acceptance.py --item M06 [grade.py options]
"""

import argparse
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
from harness_files import proof_start, slice_text  # noqa: E402
from source_facts import parse_header, project_modules  # noqa: E402

NUMERAL = re.compile(r"(?<![\w.'])(\d+)(?![\w.'])")


def as_candidate(src, item_id, mods):
    """The module source with its project imports replaced by the item's
    context import; Mathlib imports are kept."""
    _, imports = parse_header(src)
    keep = [m for m in imports if m not in mods]
    body = "\n".join(l for l in src.split("\n") if not re.match(r"^import\s", l))
    return "import RoundTrip.Context.%s\n" % item_id + "".join("import %s\n" % m for m in keep) + body


def replace_span(src, line, col, end_line, end_col, new):
    lines = src.split("\n")
    before = "\n".join(lines[:line - 1] + [lines[line - 1][:col]])
    after = "\n".join([lines[end_line - 1][end_col:]] + lines[end_line:])
    return before + new + after


def binders(stmt):
    """Top-level binder groups of a statement head, as (start, end, text)."""
    out, depth, start = [], 0, None
    opens, closes = "([{⦃", ")]}⦄"
    for i, c in enumerate(stmt):
        if c in opens:
            if depth == 0:
                start = i
            depth += 1
        elif c in closes:
            depth -= 1
            if depth == 0 and start is not None:
                out.append((start, i + 1, stmt[start:i + 1]))
        elif c == ":" and depth == 0 and not stmt.startswith(":=", i):
            break
    return out


def mutants(src, item, anchor, targets):
    """Yield (name, candidate source or None, expected verdict, note)."""
    text = slice_text(src.split("\n"), anchor["line"], anchor["column"], anchor["end_line"], anchor["end_column"])
    k = proof_start(text)
    head, tail = (text[:k], text[k:]) if k is not None else (text, "")
    is_thm = anchor["compiled_kind"] == "theorem"
    span = (anchor["line"], anchor["column"], anchor["end_line"], anchor["end_column"])

    def with_decl(new_text):
        return replace_span(src, *span, new_text)

    # Statement mutants.
    for sym, new in (("<", "≤"), ("≤", "<"), (">", "≥"), ("≥", ">")):
        j = head.find(" %s " % sym)
        if j >= 0:
            yield "weaken_inequality", with_decl(head[:j] + " %s " % new + head[j + 3:] + tail), \
                {"statement_pass": False, "failure_code": "E6", "status": "mismatch"}, "replaced %s with %s" % (sym, new)
            break
    else:
        yield "weaken_inequality", None, None, "no inequality in the anchor's statement"

    bs = binders(head)
    hyp = [b for b in bs if re.match(r"\(\s*h\w*\s*:", b[2])]
    if hyp:
        b = hyp[0]
        yield "drop_hypothesis", with_decl(head[:b[0]] + head[b[1]:] + tail), \
            {"statement_pass": False, "failure_code": "E6", "status": "mismatch"}, "removed %s" % b[2][:60]
    else:
        yield "drop_hypothesis", None, None, "the anchor has no named hypothesis binder"

    explicit = [b for b in bs if b[2].startswith("(") and ":" in b[2]]
    swap = None
    for a, b in zip(explicit, explicit[1:]):
        ta = a[2].split(":", 1)[1].strip()
        tb = b[2].split(":", 1)[1].strip()
        if ta != tb:
            swap = (a, b)
            break
    if swap:
        a, b = swap
        new_head = head[:a[0]] + b[2] + head[a[1]:b[0]] + a[2] + head[b[1]:]
        yield "swap_binders", with_decl(new_head + tail), {"statement_pass": False, "failure_code": "E6", "status": "mismatch"}, \
            "swapped %s and %s" % (a[2][:40], b[2][:40])
    else:
        yield "swap_binders", None, None, "no two adjacent explicit binders of different types"

    stmt_part = head.split(":", 1)[1] if ":" in head else ""
    m = NUMERAL.search(head, len(head) - len(stmt_part)) if stmt_part else None
    if m:
        n = int(m.group(1))
        yield "change_numeral", with_decl(head[:m.start()] + str(n + 1) + head[m.end():] + tail), \
            {"statement_pass": False, "failure_code": "E6", "status": "mismatch"}, "%d became %d" % (n, n + 1)
    else:
        yield "change_numeral", None, None, "no numeral in the anchor's statement"

    if not is_thm and tail:
        body = tail
        changed = None
        for old, new in ((" * ", " + "), (" + ", " * "), (" ∧ ", " ∨ "), (" = ", " ≠ ")):
            if old in body:
                changed = body.replace(old, new, 1)
                note = "first %r in the body became %r" % (old.strip(), new.strip())
                break
        if changed is None:
            m = NUMERAL.search(body)
            if m:
                changed = body[:m.start()] + str(int(m.group(1)) + 1) + body[m.end():]
                note = "a numeral in the body changed"
        if changed:
            # A changed body that still elaborates is a mismatch (E6); one
            # that does not has its whole value replaced by sorry, so it is
            # dropped (E4).
            yield "change_definition_body", with_decl(head + changed), \
                {"statement_pass": False, "changed_body": "fails"}, note
        else:
            yield "change_definition_body", None, None, "no operator or numeral to change in the body"
    else:
        yield "change_definition_body", None, None, "the anchor is not a definition"

    if is_thm:
        yield "proof_sorry", with_decl(head.rstrip() + " := sorry"), \
            {"statement_pass": True, "full_pass": False, "failure_code": "E7", "anchor_elaboration": "sorry"}, \
            "proof replaced by sorry"
        yield "proof_broken", with_decl(head.rstrip() + " := by\n  fail \"broken on purpose\""), \
            {"statement_pass": True, "full_pass": False, "failure_code": "E7", "anchor_elaboration": "proof stubbed"}, \
            "proof replaced by a failing tactic"
    else:
        yield "proof_sorry", None, None, "the anchor is not a theorem"
        yield "proof_broken", None, None, "the anchor is not a theorem"

    if ":" in head:
        c = head.rindex(":")
        yield "statement_broken", with_decl(head[:c + 1] + " rtUnknownIdentifier ∧" + head[c + 1:] + tail), \
            {"statement_pass": False, "failure_code": "E4", "status_in": ["missing", "dropped"]}, \
            "an unknown identifier in the statement"
    else:
        yield "statement_broken", None, None, "no type annotation in the anchor's head"

    # Module-local structure the anchor mentions, with two fields swapped.
    structs = [t for t in targets if t["kind"] == "structure" and t["name"] != anchor["name"]]
    mentioned = [t for t in structs if re.search(r"\b%s\b" % re.escape(t["name"].split(".")[-1]), text)]
    if mentioned:
        s = mentioned[0]
        stext = slice_text(src.split("\n"), s["line"], s["column"], s["end_line"], s["end_column"])
        lines = stext.split("\n")
        fld = [i for i, l in enumerate(lines) if re.match(r"^\s+\w+\s*:", l)]
        if len(fld) >= 2:
            lines[fld[0]], lines[fld[1]] = lines[fld[1]], lines[fld[0]]
            yield "reorder_structure_fields", replace_span(src, s["line"], s["column"], s["end_line"], s["end_column"], "\n".join(lines)), \
                {"statement_pass": False, "failure_code": "E5", "status": "blocked",
                 "structure": s["name"], "structure_status": "mismatch"}, "swapped the first two fields of %s" % s["name"]
        else:
            yield "reorder_structure_fields", None, None, "the structure's fields are not one per line"
    else:
        yield "reorder_structure_fields", None, None, "the anchor mentions no module-local structure"

    if explicit:
        b = explicit[-1]
        imp = "{" + b[2][1:-1] + "}"
        yield "explicit_to_implicit", with_decl(head[:b[0]] + imp + head[b[1]:] + tail), \
            {"statement_pass": True, "binder_match": False}, "%s became implicit" % b[2][:40]
    else:
        yield "explicit_to_implicit", None, None, "the anchor has no explicit binder"

    names = []
    for b in bs:
        m = re.match(r"[(\[{⦃]\s*([^:]+?)\s*:", b[2])
        if m:
            names += [n for n in m.group(1).split() if re.match(r"^[^\W\d]\w*$", n) and n not in names]
    if names:
        new_text = text
        for i, old in enumerate(names):
            new_text = re.sub(r"(?<![\w.'])%s(?![\w'])" % re.escape(old), "rtRenamed%d" % i, new_text)
        yield "rename_bound_variables", with_decl(new_text), \
            {"statement_pass": True, "status": "identical", "all_identical": True}, \
            "%d binder names renamed throughout the anchor: %s" % (len(names), ", ".join(names)[:80])
    else:
        yield "rename_bound_variables", None, None, "no named binder"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--item", required=True)
    ap.add_argument("--archive", required=True)
    ap.add_argument("--toolchain", required=True)
    ap.add_argument("--tools", required=True)
    ap.add_argument("--landrun", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--runs", type=int, default=2)
    ap.add_argument("--comparator", help="a built Comparator checkout, passed to grade.py for the strict check")
    ap.add_argument("--evaluate-only", action="store_true",
                    help="score the existing runs again without grading. Every record must come from the "
                         "candidate file as built now and from the current grader version (the hash of the "
                         "grader's source files), and each run must have used its check mode; the compiled "
                         "tools and the build are not checked")
    args = ap.parse_args()

    facts = json.load(open(os.path.join(ROOT, "results", "gate-0", "source-facts.json")))
    item = next(i for i in facts["items"] if i["id"] == args.item)
    tjson = json.load(open(os.path.join(ROOT, "results", "gate-0", "targets", args.item + ".json")))
    anchor = next(t for t in tjson["targets"] if t["name"] == item["anchor"])
    mods = project_modules(args.archive)
    src = open(os.path.join(args.archive, item["path"]), encoding="utf-8").read()

    cdir = os.path.join(args.work, "acceptance", args.item, "candidates")
    os.makedirs(cdir, exist_ok=True)
    for f in os.listdir(cdir):
        os.remove(os.path.join(cdir, f))
    expected, skipped = {}, {}
    cand = as_candidate(src, args.item, mods)
    open(os.path.join(cdir, "identity.lean"), "w").write(cand)
    expected["identity"] = {"statement_pass": True, "kernel_pass": True, "full_pass": True, "all_identical": True, "clean_compile": True,
                            "all_clean": True, "kernel_rejected": [], "s4_line_ratio": 1.0, "s4_token_ratio": 1.0,
                            "s5a": "same", "s5b_jaccard": 1.0, "failure_code": None}
    for name, msrc, exp, note in mutants(src, item, anchor, tjson["targets"]):
        if msrc is None:
            skipped[name] = note
            continue
        open(os.path.join(cdir, name + ".lean"), "w").write(as_candidate(msrc, args.item, mods))
        expected[name] = dict(exp, note=note)
    # Admission mutants.
    open(os.path.join(cdir, "add_axiom.lean"), "w").write(cand + "\naxiom rtExtraAxiom : False\n")
    expected["add_axiom"] = {"failure_code": "E2"}
    imp = item["module"]
    open(os.path.join(cdir, "import_original.lean"), "w").write(
        cand.replace("import RoundTrip.Context.%s\n" % args.item, "import RoundTrip.Context.%s\nimport %s\n" % (args.item, imp), 1))
    expected["import_original"] = {"failure_code": "E2"}
    # Truncation: a model response whose code block is cut off inside the anchor.
    lines = cand.split("\n")
    offset = len(lines) - len(src.split("\n"))
    cut = "\n".join(lines[:anchor["line"] + offset - 1] + [lines[anchor["line"] + offset - 1][:max(1, len(lines[anchor["line"] + offset - 1]) // 2)]])
    open(os.path.join(cdir, "truncated.txt"), "w").write("Here is the module.\n\n```lean\n" + cut)
    # Graded up to the cut (design 5.1): where the cut falls decides the
    # anchor's fate. Cut inside its statement, it is dropped or missing (E4);
    # cut after a definition's type, Lean keeps the type with a stubbed value:
    # a whole value of sorry is dropped (E4), and what is left of a partial
    # value is a mismatch (E6). Either way the anchor fails and every later
    # target is missing.
    expected["truncated"] = {"truncated": True, "statement_pass": False, "cut_anchor": "fails as the cut falls",
                             "earlier_identical": True, "later_missing": True}

    # The Comparator strict check (design 5.1, tests 1 and 3): for a theorem
    # anchor, the identity passes it, and a candidate whose proof of the
    # anchor is not complete is not checked.
    anchor_kind = next(t["kind"] for t in tjson["targets"] if t["name"] == item["anchor"])
    strict = bool(args.comparator) and anchor_kind == "theorem"
    if strict:
        expected["identity"]["comparator_strict"] = "pass"
        for name in ("proof_sorry", "proof_broken"):
            if name in expected:
                expected[name]["comparator_strict"] = None

    runs, timing = [], []
    if args.evaluate_only:
        import hashlib
        sys.path.insert(0, os.path.join(ROOT, "tools"))
        from grade import grader_version  # noqa: E402
        want = {os.path.splitext(f)[0]: hashlib.sha256(open(os.path.join(cdir, f), "rb").read()).hexdigest()
                for f in os.listdir(cdir)}
        gv = grader_version()
    for r in range(args.runs):
        out = os.path.join(args.work, "acceptance", args.item, "run%d" % r)
        if args.evaluate_only:
            recs_r = [json.loads(l) for l in open(os.path.join(out, "records.jsonl"))]
            have = {x["candidate"]: x.get("response_sha256") for x in recs_r}
            bad = [x["candidate"] for x in recs_r if x.get("grader_version") != gv]
            if have != want or bad:
                print("run%d does not match the candidates or the grader version %s: %s" % (r, gv, bad or
                      sorted(set(have.items()) ^ set(want.items()))))
                return 1
            runs.append(recs_r)
            timing.append(json.load(open(os.path.join(out, "run.json"))))
            continue
        cmd = [sys.executable, "-I", os.path.join(ROOT, "tools", "grade.py"), "--item", args.item,
               "--candidates", cdir, "--out", out, "--archive", args.archive, "--toolchain", args.toolchain,
               "--tools", args.tools, "--landrun", args.landrun, "--work", args.work]
        if args.comparator:
            cmd += ["--comparator", args.comparator]
        if r % 2 == 1:
            cmd.append("--check-each")
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != 0:
            print(p.stdout[-2000:], p.stderr[-2000:])
            return 1
        runs.append([json.loads(l) for l in open(os.path.join(out, "records.jsonl"))])
        timing.append(json.load(open(os.path.join(out, "run.json"))))

    # Each run's check mode, read from its record: run 0 checks the batch in
    # one process, run 1 checks each candidate in its own.
    modes = []
    for r, t in enumerate(timing):
        tags = [c["tag"] for c in t.get("check_runs", [])]
        mode = "one checker process for the batch" if "batch" in tags else "one checker process per candidate"
        if mode != ("one checker process for the batch" if r % 2 == 0 else "one checker process per candidate"):
            print("run%d used the wrong check mode: %s" % (r, tags))
            return 1
        if anchor_kind == "theorem" and (t.get("comparator") is not None) != strict:
            print("run%d %s the Comparator strict check" % (r, "lacks" if strict else "has"))
            return 1
        modes.append(mode)

    recs = {r["candidate"]: r for r in runs[0]}
    order = [t["name"] for t in tjson["targets"]]
    ai = order.index(item["anchor"])
    results = {}
    for name, exp in sorted(expected.items()):
        rec = recs.get(name)
        got = {}
        ok = rec is not None
        if rec:
            anch = next((t for t in rec.get("targets", []) if t["name"] == item["anchor"]), {})
            rows = rec.get("targets", [])
            byname = {t["name"]: t for t in rows}
            s4 = rec.get("s4") or {}
            got = {"failure_code": rec.get("failure_code"), "statement_pass": rec.get("statement_pass"),
                   "kernel_pass": rec.get("kernel_pass"), "full_pass": rec.get("full_pass"), "truncated": rec.get("truncated"),
                   "clean_compile": rec.get("clean_compile"), "status": anch.get("status"),
                   "binder_match": anch.get("binder_match"),
                   "anchor_elaboration": anch.get("elaboration_status"),
                   "all_identical": all(t["status"] == "identical" for t in rows) if rows else None,
                   "all_clean": all(t["elaboration_status"] == "clean" for t in rows) if rows else None,
                   "kernel_rejected": rec.get("kernel_rejected"),
                   "s4_line_ratio": s4.get("line_ratio"), "s4_token_ratio": s4.get("token_ratio"),
                   "s5a": rec.get("s5a"), "s5b_jaccard": rec.get("s5b_jaccard"),
                   "earlier_identical": all(byname.get(n, {}).get("status") == "identical" for n in order[:ai])
                   if rows else None,
                   "later_missing": all(byname.get(n, {}).get("status") == "missing" for n in order[ai + 1:])
                   if rows else None,
                   "comparator_strict": (rec.get("comparator_strict") or {}).get("result")}
            if "structure" in exp:
                got["structure"] = exp["structure"]
                got["structure_status"] = byname.get(exp["structure"], {}).get("status")
            if "cut_anchor" in exp:
                code, st, el = rec.get("failure_code"), anch.get("status"), anch.get("elaboration_status")
                kind = next((t["kind"] for t in tjson["targets"] if t["name"] == item["anchor"]), None)
                fits = ((code == "E4" and st in ("missing", "dropped"))
                        or (code == "E6" and st == "mismatch" and el in ("proof stubbed", "sorry")
                            and kind in ("def", "abbrev", "instance")))
                got["cut_anchor"] = "fails as the cut falls" if fits else "%s, %s, %s" % (code, st, el)
            if "changed_body" in exp:
                code, st, el = rec.get("failure_code"), anch.get("status"), anch.get("elaboration_status")
                fits = (code == "E6" and st == "mismatch") or (code == "E4" and st == "dropped"
                                                                and el == "proof stubbed")
                got["changed_body"] = "fails" if fits else "%s, %s, %s" % (code, st, el)
            for k, v in exp.items():
                if k == "note":
                    continue
                # An expectation "<key>_in" holds when the value of <key> is one of the list.
                if k.endswith("_in"):
                    got[k[:-3]] = got.get(k[:-3])
                    if got[k[:-3]] not in v:
                        ok = False
                elif got.get(k) != v:
                    ok = False
        results[name] = {"expected": exp, "got": got, "pass": ok}

    def strip(run):
        # Times and memory differ between runs by nature; nothing else may.
        return [dict(r, resources=None) for r in run]
    deterministic = len(runs) >= 2 and all(strip(r) == strip(runs[0]) for r in runs[1:])
    # No Comparator pass may coincide with a checker mismatch (design 5.1,
    # test 3), in any run.
    disagreements = sorted({"run%d %s" % (k, r["candidate"]) for k, run in enumerate(runs) for r in run
                            if (r.get("comparator_strict") or {}).get("result") == "pass"
                            and next((t.get("status") for t in r.get("targets", []) if t["name"] == item["anchor"]),
                                     None) not in ("identical", "defeq")})
    # Every proof file of the proven-equal tier that a note names must have
    # been kept beside the record, in every run.
    audit_missing = sorted({"run%d %s: %s" % (k, r["candidate"], f) for k, run in enumerate(runs) for r in run
                            for f in r.get("equiv_files_missing") or []})
    strict_summary = {"checked": strict,
                      "results": {r["candidate"]: r.get("comparator_strict") for r in runs[0]
                                  if r.get("comparator_strict") is not None},
                      "pass_with_checker_mismatch": disagreements}
    summary = {"item": args.item, "anchor": item["anchor"], "mutants": results, "skipped": skipped,
               "deterministic": deterministic, "runs": len(runs), "check_modes": modes,
               "timing": timing,
               "comparator_strict": strict_summary, "equiv_files_missing": audit_missing,
               "all_pass": all(v["pass"] for v in results.values()) and deterministic and not disagreements
               and not audit_missing}
    os.makedirs(os.path.join(ROOT, "results", "gate-0", "acceptance"), exist_ok=True)
    with open(os.path.join(ROOT, "results", "gate-0", "acceptance", args.item + ".json"), "w") as f:
        json.dump(summary, f, indent=2, sort_keys=True)
        f.write("\n")
    for k, v in sorted(results.items()):
        print("%-26s %s %s" % (k, "pass" if v["pass"] else "FAIL", "" if v["pass"] else json.dumps(v["got"])))
    for k, v in sorted(skipped.items()):
        print("%-26s skipped: %s" % (k, v))
    print("deterministic:", deterministic)
    return 0 if summary["all_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
