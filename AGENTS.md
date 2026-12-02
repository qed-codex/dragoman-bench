# AGENTS.md — Dragoman Bench

Engineering and scientific rules for humans and AI agents working on Dragoman Bench (`tools/`, `tools/lean/`, `prompts/`, `config/`, `harness/`, `docs/`, `results/`).

## What Dragoman Bench Is
A deterministic, Lean-kernel-judged `Lean 4 -> English -> Lean 4` round-trip benchmark over pinned modules of `leanprover-community/riemann-hypothesis` (`Lean v4.33.1`, Mathlib `0df444a360ea`) and seeded synthetic modules (`MIT` code, `CC-BY-4.0` text). No human and no LLM participates in grading. Keep the standalone tool repo (`dragoman`) frozen until Gate 2 finishes here—do not split shared code across two repos mid-calibration.

## Verification Loops & Commands
Scale verification to the blast radius of your change:
- **Targeted offline Python loop (~1–2 s, OS-portable):**
  `python3 -m py_compile tools/*.py && python3 -m unittest discover -s tools -p "test_*.py"`
  Keep unit tests for `lean_lex`, `metrics`, `grade.admit`, prompt templates, and path/attribution scrubbing 100% in-memory and read-only (never mutating `results/gate-0/` during unit test runs). Pin Python dependencies (`tiktoken`) in `pyproject.toml`.
- **Linux Lean & sandbox gate (< 3 min on the Linux build host, zero API spend):**
  `lake build` (in `tools/lean/`), `python3 tools/checker_selftest.py ...`, `python3 tools/sandbox_test.py --item M06 ...`, `python3 tools/acceptance.py ...`, `python3 tools/report.py`, and `python3 tools/manifest.py --check`.
- **Paid model runs (`tools/gate1.py`, explicit human sign-off required):**
  Default tests make **zero** network or LLM API calls. Every paid run requires an explicit `--cap <usd>`, pre-call `in_flight` worst-case spend reservation on disk before opening a request, and SSE streaming so long `xhigh` reasoning calls never drop unrecorded spend.

---

## Attribution, Privacy & Repository Hygiene (Non-Negotiable)

1. **Zero AI or vendor self-attribution:**
   - **Never** credit, disclose, or name any AI model, assistant, tool, or vendor as author, designer, developer, or reviewer anywhere in `README.md`, `docs/`, source comments, reports, commit messages, or git trailers (`Co-Authored-By`, etc.).
   - Model and vendor names appear **strictly** as evaluated benchmark test subjects (and in required `writer` metadata on generated benchmark outputs).
2. **Commit identity & zero local path leaks:**
   - Author and commit strictly as `dial481 <248182468+dial481@users.noreply.github.com>` with no trailers.
   - Never commit absolute host or container paths, including home, workspace and temporary directories, API keys, or compiled `.olean`/`.ilean` artifacts. Scrub work and scratch prefixes to `<work>/` and `<check>/` in all saved logs and `.out` files (`grade.py`, `RtCheck.lean`), enforced by `tools/test_*.py`.
3. **Compact artifacts & living docs:**
   - Keep `results/gate-0/checker-selftest.json` compact (`< 50 KB`: store full `got` payloads only on failing cases) and update `results/gate-0/manifest.json` via `tools/manifest.py`.
   - Keep prose structured and concise. Never stack reverse-chronological `"What changed from v0.3.X..."` blocks at the top of specs or write multi-hundred-word unbroken paragraphs; git history preserves prior versions.

---

## Kernel Soundness, Scientific & Systems Invariants

1. **Trust the Lean kernel — freeze `S2b″` CTF gadget heuristics:**
   - Candidate code is untrusted: elaborate inside the isolated Linux namespace + `chroot` + `cgroup` + `tmpfs` + `landrun` sandbox (`rtelab`), never load candidate `.olean`s into trusted processes, and derive all verdicts from kernel replay of `lean4export` (`rtcheck`) plus `Comparator` (`Stage 5`).
   - Reformalizers never see the original Lean source. **Freeze `S2b″`** (`alike`, `abstractTruths`, `holdsStatement`, `usesChoice` in `tools/lean/RtCheck.lean`)—do **not** add further syntactic heuristics chasing contrived dependent-type smuggling gadgets.
   - Report **two** automated per-target scores side by side with zero human hand-grading:
     1. `statement_pass` (current strict syntactic + kernel check, preserving all existing self-test and acceptance invariants), and
     2. `kernel_pass` (pure Lean kernel `defeq` / `proven_equal` under standard axioms, allowing universe-polymorphic instantiation `Type u -> Type 0` when a candidate proves a strictly more general statement than `Type 0`).
2. **Standalone prompt files & direct vendor APIs:**
   - Load prompts from versioned files under `prompts/` (`informalize.txt`, `reformalize.txt`, `account_repair.txt`) recorded by SHA-256—never regex-scrape live prompts out of prose `docs/design.md` in `gate1.py` or `report.py`.
   - Call each closed frontier vendor's native API directly (with OpenAI-compatible support for self-hosted/open-weight models) so routers cannot substitute models or silently truncate reasoning settings.
3. **Process & concurrency safety in grading:**
   - Batch `proveEqual` tactic strategies per candidate into a single `lean` invocation (with per-theorem `maxHeartbeats` and line-anchored `#print axioms` checks) rather than spawning 9 separate Mathlib-loading processes per definition.
   - Guard `Cgroup` creation and `Cgroup.sweep()` in `tools/grade.py` with a single host-wide lockfile named `rtgrade-cgroup.lock` in the host temporary directory so parallel item runs with separate `--work` directories never delete each other's active cgroups.
4. **One-pass review materiality bar:**
   - Reviews (human or subagent) get **one pass per milestone** and block **only** on: (a) sandbox escapes or kernel-replay soundness bugs, (b) unrecorded API spend or concurrency races/hangs, (c) self-attribution or path leaks, or (d) false negatives on real Mathlib code. Mark adversarial `S2b″` type-smuggling hypotheticals `WONTFIX`.
