"""Gate 0 report: assembles results/gate-0/REPORT.md from the result files.

Every result in the report is read from a file under results/gate-0/; the
text around the results, and the settings of a test where the report names
them, are written here. Sections whose results do not exist yet say so.

Usage:
    python3 tools/report.py
"""

import json
import os
import sys

from prompt_templates import load_templates, template_hashes

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R = os.path.join(ROOT, "results", "gate-0")


def load(name):
    p = os.path.join(R, name)
    return json.load(open(p)) if os.path.exists(p) else None


# Rows of the library-function check that must pass (see checker_selftest.py).
DATA_ROWS = ("RT.natBound", "RT.zeroDefault", "RT.spelled", "RT.registered", "RT.deepData", "RT.emptyWritten",
             "RT.libCarColour", "RT.libSuitColour")


def fmt(n):
    return "{:,}".format(n) if isinstance(n, int) else str(n)


def section_source(out):
    f = load("source-facts.json")
    out.append("## Step 1. Source facts\n")
    if not f:
        out.append("Not run.\n")
        return
    out.append("Archive at `%s`, Rosetta at `%s`. %s project files, %s header import lines. "
               "All checks pass: %s.\n" % (f["heads"]["archive"], f["heads"]["rosetta"],
                                          fmt(f["archive"]["project_lean_files"]), fmt(f["archive"]["import_lines"]),
                                          "yes" if f["all_checks_pass"] else "NO"))
    out.append("| ID | Lines | Bytes | Anchor line | Closure | Matches design |\n|---|---:|---:|---:|---:|---|")
    for i in f["items"]:
        out.append("| %s | %s | %s | %s | %s | %s |" % (i["id"], fmt(i["found"]["lines"]), fmt(i["found"]["bytes"]),
                                                       i["found"]["anchor_line"], fmt(i["found"]["closure"]),
                                                       "yes" if all(i["checks"].values()) else "NO"))
    out.append("\n| Phase | Modules | Design | Match |\n|---|---:|---:|---|")
    for p in f["phases"]:
        out.append("| %s | %s | %s | %s |" % (p["name"], fmt(p["modules"]), fmt(p["expected_modules"]),
                                             "yes" if p["match"] else "NO"))
    out.append("")


def section_build(out):
    b = load("build-phase-A.json")
    out.append("## Step 2. Phase A build\n")
    if not b:
        out.append("No build record yet.\n")
        return
    h = b["host"]
    out.append("Host: %s, %d CPUs, %s KiB memory, %s. Lean: %s.\n" % (
        h["cpu_model"], h["cpus"], fmt(h["mem_total_kib"]), h["os"], b["lean_version"].splitlines()[0]))
    out.append("| Item | Status | Wall s | CPU s | Peak memory KiB | Modules built | Note |\n|---|---|---:|---:|---:|---:|---|")
    for a in b["attempts"]:
        cpu = (a["cpu_user_seconds"] or 0) + (a["cpu_system_seconds"] or 0) if a["cpu_user_seconds"] is not None else None
        note = a.get("converted") or a.get("reconstructed") or a.get("note") or ""
        out.append("| %s | %s | %s | %s | %s | %s | %s |" % (a["item"], a["status"], a["wall_seconds"],
                                                            round(cpu, 1) if cpu is not None else "",
                                                            fmt(a["peak_rss_kib_largest_process"]) if a["peak_rss_kib_largest_process"] else "",
                                                            a["modules_built"], note[:80]))
    out.append("\nComplete: %s. Total wall-clock %s s over all attempts.\n" % (
        "yes" if b.get("complete") else "no", b.get("total_wall_seconds")))
    notes = [(a["item"], a["peak_note"]) for a in b["attempts"] if a.get("peak_note")]
    if notes:
        out.append("Peak memory notes: " + "; ".join("%s: %s" % n for n in notes) + ".\n")
    # Extrapolation to Phase B, from the attempts with CPU figures.
    known = [a for a in b["attempts"] if a["cpu_user_seconds"] is not None and a["modules_built"]]
    mods = sum(a["modules_built"] for a in known)
    cpu = sum(a["cpu_user_seconds"] + (a["cpu_system_seconds"] or 0) for a in known)
    built = sum(a["modules_built"] for a in b["attempts"])
    facts = load("source-facts.json")
    if mods and facts and b.get("complete"):
        per = cpu / mods
        peak = b.get("peak_rss_kib_largest_process")
        out.append("### Extrapolation to Phase B\n")
        out.append("Attempts with CPU figures built %d of the %d modules, using %.1f CPU seconds: %.1f CPU "
                   "seconds per module. Phase B's extra modules at that rate:\n" % (mods, built, cpu, per))
        out.append("| Phase | Modules | Beyond Phase A | CPU hours | Wall hours at 2 CPUs | Wall hours at 32 CPUs |\n"
                   "|---|---:|---:|---:|---:|---:|")
        for ph in facts["phases"]:
            if ph["name"] == "A":
                continue
            extra = ph["modules"] - built
            h = extra * per / 3600
            out.append("| %s | %s | %s | %.0f | %.0f | %.1f |" % (ph["name"], fmt(ph["modules"]), fmt(extra), h, h / 2, h / 32))
        out.append("\nThese figures are estimates from Phase A's rate, with three limits. Phase A's modules need not "
                   "cost what the rest of the archive costs. The wall times assume every CPU busy, which the import "
                   "graph may not allow. The largest Lean process here peaked at %s KiB, so memory may limit how "
                   "many modules build at once before CPUs do (about %d per 64 GiB). Other Gate 0 work also ran on "
                   "this machine during the build, so Phase A's wall time is longer than the build alone would "
                   "take.\n" % (fmt(peak), (64 << 20) // peak if peak else 0))


def section_targets(out):
    out.append("## Step 3. Targets\n")
    d = os.path.join(R, "targets")
    if not os.path.isdir(d):
        out.append("Not run.\n")
        return
    out.append("| Item | Targets | Design | Private | Generated (excluded) | Kinds | Pass |\n|---|---:|---:|---:|---:|---|---|")
    for f in sorted(os.listdir(d)):
        t = json.load(open(os.path.join(d, f)))
        kinds = {}
        for x in t["targets"]:
            kinds[x["kind"]] = kinds.get(x["kind"], 0) + 1
        out.append("| %s | %d | %d | %d | %d | %s | %s |" % (
            t["item"], len(t["targets"]), t["expected"]["public_declarations"], len(t["private"]),
            len(t.get("generated", [])), ", ".join("%s %d" % kv for kv in sorted(kinds.items())),
            "yes" if all(t["checks"].values()) else "NO"))
    out.append("")


def section_inputs(out):
    out.append("## Step 4. Inputs, context and challenge files\n")
    i = load("inputs.json")
    h = load("harness-files.json")
    if not i:
        out.append("Not run.\n")
        return
    out.append("Token counts use the o200k_base tokenizer; other vendors' counts come from Gate 1 usage data.\n")
    out.append("| Item | Source tokens | Declarations tokens | Pack tokens | Pack bytes | Pack files | Context file | Challenge file |\n|---|---:|---:|---:|---:|---:|---|---|")
    for k in sorted(i):
        s = i[k]["sizes"]
        hk = (h or {}).get(k, {})
        out.append("| %s | %s | %s | %s | %s | %d | %s | %s |" % (
            k, fmt(s["source"]["tokens_o200k_base"]), fmt(s["declarations"]["tokens_o200k_base"]),
            fmt(s["context"]["tokens_o200k_base"]), fmt(s["context"]["bytes"]), i[k]["owning_files"],
            "compiles" if hk.get("context_file_build", {}).get("exit_code") == 0 else "?",
            "compiles" if hk.get("challenge_file_build", {}).get("exit_code") == 0 else "?"))
    out.append("")


# Gate 0 measured these two messages with one additional leading newline
# from the Markdown fence (one standalone o200k_base token before "You").
# A changed template is measured afresh.
MEASURED_TOKENS = {
    "a11ca3f4928c0d6d29e9501b8e0df8c32c0cb75f22d528384cc8121caf1ec016": 488 - 1,
    "45de9b6ea3c49becb2cd15279876ecf27ccdd5dbdc8de43889d3d67316e975f1": 338 - 1,
}


def template_tokens(text, sha256):
    if sha256 in MEASURED_TOKENS:
        return MEASURED_TOKENS[sha256]
    import tiktoken
    return len(tiktoken.get_encoding("o200k_base").encode_ordinary(text))


def section_cost(out):
    """Lower bounds on model input tokens per item, from the measured sizes.
    Accounts are not written yet, so the reformalize prompts count the
    template and the pack only."""
    i = load("inputs.json")
    out.append("## Projected model input tokens (lower bounds)\n")
    if not i:
        out.append("No inputs yet.\n")
        return
    templates = load_templates()
    hashes = template_hashes(templates)
    out.append("| Prompt template | SHA-256 |\n|---|---|")
    out.extend(f"| `{key}.txt` | `{sha}` |" for key, sha in hashes.items())
    out.append("")
    tpl = {k.upper(): template_tokens(templates[k], hashes[k]) for k in ("informalize", "reformalize")}
    models, samples = 7, 3
    out.append("o200k_base tokens. Per item, with %d models and %d samples: %d informalize calls, "
               "%d reformalize calls and %d names-only control calls. The template is counted once per call; "
               "accounts are not included, so the reformalize figures are lower bounds. "
               "INFORMALIZE template %d tokens, REFORMALIZE template %d.\n" % (
                   models, samples, models * samples, models * samples * models, models * samples,
                   tpl["INFORMALIZE"], tpl["REFORMALIZE"]))
    out.append("| Item | Pack | Source | Informalize, per call | Reformalize, per call (without account) | Item total (millions) |\n|---|---:|---:|---:|---:|---:|")
    grand = 0
    for k in sorted(i):
        s = i[k]["sizes"]
        pack, src, decl = (s["context"]["tokens_o200k_base"], s["source"]["tokens_o200k_base"],
                           s["declarations"]["tokens_o200k_base"])
        inf = tpl["INFORMALIZE"] + decl + pack + src
        ref = tpl["REFORMALIZE"] + pack
        total = models * samples * inf + models * samples * models * ref + models * samples * ref
        grand += total
        out.append("| %s | %s | %s | %s | %s | %.2f |" % (k, fmt(pack), fmt(src), fmt(inf), fmt(ref), total / 1e6))
    out.append("\nTotal over these items: %.2f million input tokens, before accounts and repair turns.\n" % (grand / 1e6))


def section_acceptance(out):
    out.append("## Step 7. Acceptance tests\n")
    d = os.path.join(R, "acceptance")
    if not os.path.isdir(d):
        out.append("Not run.\n")
    else:
        for f in sorted(os.listdir(d)):
            a = json.load(open(os.path.join(d, f)))
            out.append("### %s (anchor `%s`)\n" % (a["item"], a["anchor"]))
            out.append("All pass: %s. Identical records over %d runs (%s): %s. Proof files named in notes "
                       "but not kept: %s.\n" % (
                "yes" if a["all_pass"] else "NO", a["runs"], "; ".join(a.get("check_modes", [])),
                "yes" if a["deterministic"] else "NO", ", ".join(a.get("equiv_files_missing", [])) or "none"))
            dual = all("kernel_pass" in v["got"] for v in a["mutants"].values())
            columns = " Statement pass | Kernel pass |" if dual else ""
            out.append("| Case | Expected | Result |" + columns + "\n|---|---|---|" + ("---|---|" if dual else ""))
            for k, v in sorted(a["mutants"].items()):
                exp = ", ".join("%s=%s" % (kk, vv) for kk, vv in sorted(v["expected"].items()) if kk != "note")
                result = "pass" if v["pass"] else "FAIL: %s" % json.dumps(v["got"])
                scores = " %s | %s |" % (v["got"]["statement_pass"], v["got"]["kernel_pass"]) if dual else ""
                out.append("| %s | %s | %s |%s" % (k, exp, result, scores))
            if a["skipped"]:
                out.append("\nNot applicable: " + "; ".join("%s (%s)" % kv for kv in sorted(a["skipped"].items())) + ".")
            t = a["timing"][0]
            if "grader_version" in t:
                out.append("\nRecorded grader: `%s`." % t["grader_version"])
            runs = t.get("check_runs", [])
            out.append("\nFirst run: %d candidates, %d elaborated one process each; checker runs: %s.\n" % (
                t.get("candidates", 0), t.get("elaborated", 0),
                ", ".join("%s %s s" % (r["tag"], r["seconds"]) for r in runs)))
            cs_ = a.get("comparator_strict") or {}
            if cs_.get("checked"):
                out.append("Comparator strict check: %s. A Comparator pass where the checker found a mismatch: %s.\n" % (
                    "; ".join("%s %s (%s)" % (k, v["result"], v["message"]) for k, v in sorted(cs_["results"].items()))
                    or "no candidate was eligible",
                    ", ".join(cs_["pass_with_checker_mismatch"]) or "none"))
            elif cs_:
                out.append("Comparator strict check: not applicable (the anchor is not a theorem).\n")
    cs = load(os.path.join(R, "checker-selftest.json"))
    if cs:
        out.append("### Checker self-test\n")
        out.append("All pass: %s (%d cases, each checked alone and in one batch).\n" % (
            "yes" if cs["all_pass"] else "NO", len(cs["cases"])))
        out.append("| Case | Result |\n|---|---|")
        for k, v in sorted(cs["cases"].items()):
            out.append("| %s | %s |" % (k, "pass" if v["pass"] else "FAIL"))
        b = cs.get("small_defeq_budget", {})
        out.append("\nA small definitional-equality budget (400 thousand heartbeats, alone and late in a batch; "
                   "100 must fail on the budget): %s.\n" % (
                       "pass" if b == {"single": ["defeq", False], "batch": ["defeq", False],
                                       "too_small": ["mismatch", True]} else "FAIL %s" % json.dumps(b)))
        ib = cs.get("instance_before_its_type")
        if ib:
            out.append("An unnamed instance graded before the type its type names, beside a constant of another "
                       "type under its generated name: %s, %s, from %s.\n" % (
                           ib["status"], (ib["outcome"] or "").replace("_", " "), ib["candidate"]))
        rd = cs.get("report_disagrees")
        if rd:
            out.append("A report that disagrees with the export about a type's binders fails the candidate: %s "
                       "(\"%s\").\n" % ("yes" if rd["error"] and not rd["targets_scored"] else "NO", rd["error"]))
        pc = cs.get("prefix_collision_refused")
        if pc:
            out.append("An original that declares names under the prefix the candidate is renamed under is refused, "
                       "with no rows: %s.\n" % (
                           "yes" if "the prefix the candidate is renamed under" in pc["error"]
                           and not pc["targets_scored"] else "NO"))
        lt = cs.get("library_constructor_type")
        if lt:
            out.append("A type stored by a library constructor in an instance argument (`Std.Do.PostShape.arg "
                       "(Fin (3 - 1))` for `(Fin (1 + 1))`) gives %s, %s, compared as written: %s.\n" % (
                           lt["status"], (lt["outcome"] or "").replace("_", " "),
                           "yes" if "written differently" in lt["note"] else "NO"))
        lf = cs.get("library_function_type")
        if lf:
            rows = lf["rows"]
            out.append("Types stored by library functions in instance arguments (`Shared.asDefault (Fin (3 - 1))` "
                       "for `(Fin (1 + 1))`, with the type given explicitly, implicitly, to a structure that is "
                       "not a class, through an abbreviation of the result type, also named in the result type, specialized at the call, as a proposition or a family of them, by an instance, through a projection, at a type stuck at a variable, kept inside a function, also when the result type names it, or through an instance Lean prefers; a type used only to compute data; a truth value named by another library definition or written out, or reached by a projection; a type stored through a proof that ties a type to a universe, held in a proposition or in data too, or handed to a function given as an argument; a truth value or a named object of the module given to a library definition that does not use it; two library definitions hiding different claims): %s; data given the same way (`Shared.asNat 2` for `(1 + 1)`), a type a definition discards, a faithful spelling of a stored type, the instance itself, data from a deep library definition moved into a helper, a default with no type or proposition in it written out, and the two module definitions used: %s.\n" % (
                           ", ".join("%s %s" % (rows[n]["status"], (rows[n]["outcome"] or "").replace("_", " "))
                                     for n in rows if n not in DATA_ROWS),
                           ", ".join("%s %s" % (rows[n]["status"], (rows[n]["outcome"] or "").replace("_", " "))
                                     for n in DATA_ROWS if n in rows)))
        el = cs.get("equiv_limits")
        if el:
            out.append("The proven-equal tier's limits: every strategy stopped at once gives %s, %s, with %s "
                       "stops counted; a cap of 0 proofs gives %s, %s; a lemma proved by sorry that a strategy "
                       "finds shows sorryAx in Lean's output and is refused: %s.\n" % (
                           el["timeout"]["status"], el["timeout"]["outcome"].replace("_", " "),
                           el["timeout"]["equiv_timeouts"], el["cap"]["status"],
                           el["cap"]["outcome"].replace("_", " "),
                           "yes" if el["sorry_lemma_found_and_refused"] else "NO"))
        kb = cs.get("kernel_budget")
        if kb:
            out.append("A kernel budget of one thousand heartbeats: %d declarations rejected, %d of them for the "
                       "budget or for needing one that was; targets wrong: %s; not decided: %d.\n" % (
                           kb["rejected"], kb["rejected_for_budget"], ", ".join(kb["wrong"]) or "none",
                           kb["not_decided"]))
            ib = kb.get("instance_beside_stubs")
            if ib:
                out.append("A faithful instance under a name of its own that the kernel's budget rejects, beside two "
                           "definitions of its type that are sorry and accepted: %s (rejected for the budget: %s; "
                           "the definitions accepted: %s).\n" % (
                               (ib["outcome"] or "").replace("_", " "),
                               "yes" if ib["faithful_rejected_for_budget"] else "NO",
                               "yes" if ib["stubs_accepted"] else "NO"))
        lint = cs.get("parser_lint", {})
        if lint:
            n_tricks = sum(1 for v in lint.values() if v.get("forbidden"))
            out.append("Lint at Lean's parser: %d files that hide a command from a text lint, %d ordinary; "
                       "all pass: %s; code ran in none: %s.\n" % (
                           n_tricks, len(lint) - n_tricks, "yes" if all(v["pass"] for v in lint.values()) else "NO",
                           "yes" if not any(v["code_ran"] for v in lint.values()) else "NO"))
        else:
            out.append("")
    at = load(os.path.join(R, "admission-test.json"))
    if at:
        n_rej = sum(1 for v in at["cases"].values() if v.get("expected") == "E2")
        n_adm = sum(1 for v in at["cases"].values() if v.get("expected") == "admitted")
        out.append("### Admission test\n")
        out.append("All pass: %s (%d files that must be rejected, %d that must be admitted, %d code-block cases).\n" % (
            "yes" if at["all_pass"] else "NO", n_rej, n_adm, len(at["cases"]) - n_rej - n_adm))
    for f in sorted(os.listdir(R)):
        if f.startswith("sandbox-test-"):
            s = json.load(open(os.path.join(R, f)))
            out.append("### Sandbox test (%s)\n" % s["item"])
            out.append("All attempts failed: %s. Lint: %s. Static check: %s. Process left running after the "
                       "elaboration wrote its file: %s.\n" % (
                           "yes" if s["all_attempts_failed"] else "NO", s["lint"]["detail"] or "admitted",
                           s["static_check"], "yes" if s["lean_probe"]["late_file_written"] else "no"))
            for line in s["lean_probe"]["lines"]:
                out.append("- Lean: %s" % line.splitlines()[0])
            for k, v in sorted(s["python_probe"].get("attempts", {}).items()):
                out.append("- Probe, %s: %s" % (k, v))
            out.append("\nNo capabilities (capget, bounding set, no_new_privs): %s.\n" % (
                "yes" if s.get("no_capabilities") else "NO"))
            gk = s.get("grader_killed")
            if gk:
                out.append("A sandbox whose grader is killed (SIGKILL) dies with it: %s (%d processes left).\n" % (
                    "yes" if gk.get("sandbox_died_with_the_grader") else "NO", gk.get("left_running", 0)))
            for k, v in sorted(s.get("resource_probes", {}).items()):
                out.append("- Limit, %s: stopped by %s after %s s (control group %s)." % (
                    k, v["limit"], v["seconds"], v["cgroup"] or "none"))
            out.append("")


def section_comparator(out):
    out.append("## Step 6. Comparator\n")
    c = load(os.path.join(R, "comparator.json"))
    if not c:
        out.append("Not run yet.\n")
        return
    u = c["upstream_tests"]
    out.append("Checkout: the `v4.33.0` tag (`%s`) with `tools/comparator/v4.33.0-ports.patch` (SHA-256 `%s`), "
               "the port of `41a0907` and `2312244`. The checkout holds exactly the tag and the patch: %s. "
               "All pass: %s.\n" % (c["comparator_checkout_head"][:7], c.get("patch_sha256", "")[:16],
                                    "yes" if c.get("checkout_is_tag_plus_patch") else "NO",
                                    "yes" if c["all_pass"] else "NO"))
    out.append("Comparator's own tests: %d of %d pass (runner exit code %d). Each test expects Comparator to "
               "accept or reject; the message is the one Comparator gave when it rejected.\n" % (
                   u["passed"], u["count"], u["exit_code"]))
    out.append("| Test | Result | Message |\n|---|---|---|")
    for k, v in sorted(u["tests"].items()):
        msg = v.get("message") or ""
        if v.get("panic"):
            msg += " (lean4export: %s)" % v["panic"]
        out.append("| %s | %s | %s |" % (k, v.get("result"), msg))
    out.append("\nThe quotient check of `41a0907` is reached by `quot_mismatch`: %s; its message above comes "
               "from that check. The patch's copy of the test also defines the constants that `2312244` added to "
               "the compared list, since lean4export aborts on a file that lacks one (the test's own comment says "
               "so). `char_ofnat_issue` and `primitive_issue` are rejected when lean4export stops at a constant "
               "missing from the exploit file, which the table names. `String.mk` is one of the constants "
               "`2312244` added; in Lean v4.33 it is a deprecated definition in `Init.Data.String.Bootstrap`, which "
               "`primitive_issue`'s exploit file does not import.\n" % (
                   "yes" if c.get("quotient_check_reached") else "NO"))
    out.append("Confirmations for this benchmark (`tools/comparator/tests/`):\n")
    out.append("| Test | What it checks | Result | Message |\n|---|---|---|---|")
    for k, v in sorted(c["confirmations"].items()):
        out.append("| %s | %s | %s | %s |" % (k, v["checks"], v.get("result"), v.get("message") or ""))
    out.append("")


def section_deviations(out):
    out.append("## Departures from the work order\n")
    out.append("- Stage 2: the work order asks for landrun with the systemd-run guard from Comparator's README. "
               "This environment has no systemd (process 1 is not systemd), so the guard cannot run. The sandbox "
               "uses private network, mount, PID, UTS and IPC namespaces, a root of its own holding only the "
               "listed folders, no capabilities, and landrun; see design v0.3.3, stage 2.")
    out.append("- Stage 2: memory and tasks are limited by a control group (version 1 here) instead of systemd-run's "
               "scope, CPU time per process by prlimit, and the scratch folder's size by a size-limited tmpfs.")
    out.append("- Stage 5: the work order pins Comparator's `v4.33.0` tag with two later commits applied; they do "
               "not apply as they stand (`41a0907` calls `Lean.Kernel.Environment.replay`, which Lean v4.33 lacks, and "
               "`2312244` conflicts with the tag), so the grader uses a port of both (step 6). Comparator's own "
               "`lake build` is replaced by modules the grader compiles in its sandbox, with stand-ins for `lake`, "
               "`which` and `git`; see design v0.3.3, stage 5.")
    out.append("")


def versions(out):
    out.append("## Versions\n")
    pins = json.load(open(os.path.join(ROOT, "config", "pins.json")))
    out.append("- Archive `%s`; Lean %s; Mathlib `%s`; Rosetta `%s`." % (
        pins["archive"]["commit"], pins["lean"], pins["mathlib"], pins["rosetta"]["commit"]))
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    from grade import grader_version
    out.append("- Grader version `%s` (the hash of the grader's files, as `tools/grade.py` records it)." % grader_version())
    man = os.path.join(ROOT, "tools", "lean", "lake-manifest.json")
    if os.path.exists(man):
        for p in json.load(open(man)).get("packages", []):
            out.append("- Tool dependency %s at `%s`." % (p["name"], p.get("rev")))
    out.append("")


def main():
    out = ["# Gate 0 report\n",
           "Generated by `tools/report.py` from the files in `results/gate-0/`.\n"]
    section_source(out)
    section_build(out)
    section_targets(out)
    section_inputs(out)
    section_cost(out)
    section_comparator(out)
    section_acceptance(out)
    section_deviations(out)
    versions(out)
    with open(os.path.join(R, "REPORT.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()
