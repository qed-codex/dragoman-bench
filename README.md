# Dragoman Bench

Lean → English → Lean. One model reads a Lean module from the proof archive for the Riemann Hypothesis and writes an English account of it. A model, the same one or another, reads that account and writes the module again. The Lean toolchain checks whether the rebuilt statements match the originals. No person and no model takes part in judging.

Part of QED Codex. Independent project. Not affiliated with any AI vendor.

## Status

Gate 0 (environment and grader), Gate 1 (pilot), and Gate 2 calibration (`results/gate-2/`) are complete.

- Step 1, source facts: done for all ten items; every figure in the design reproduces.
- Step 2, Phase A build: complete for M02, M03, M06, M07, M09 and M10; the record is `results/gate-0/build-phase-A.json`.
- Steps 3 and 4, targets and inputs: done for all six Phase A items. Context packs list three unused declarations of the same file with each used one.
- Step 5, grader: `tools/grade.py` with the Lean tools `rtelab` (elaboration in the sandbox) and `rtcheck` (the checker). Reworked after internal reviews and an outside review; see design section 3. Every target and anchor receives a strict statement score and an independent kernel score. The strict outcome is correct, wrong or not decided. A definition may also pass by a proof that its value equals the original's. Statements, types and the claims inside values must be written alike, as well as equal by definition. The rule, its argument, its limits and its tests are in `docs/equivalence.md`.
- Step 6, Comparator: the `v4.33.0` tag needs a port of two later fixes; the port passes Comparator's own 15 tests and the six confirmations (`results/gate-0/comparator.json`). Upstream's test of the quotient fix stopped reaching that check after the second fix; the port's copy of the test reaches it. The grader's Comparator strict check uses the port, for theorem anchors (M07 and M09 in Phase A).
- Step 7, tests: the checker self-test, the admission test and the sandbox test pass, and acceptance passes on all six Phase A items, each graded twice with identical records (`results/gate-0/acceptance/`). `results/gate-0/REPORT.md` summarizes Gate 0.
- Gate 1, Stage A: M06 on `deepseek/deepseek-v4.1-flash-1017` through OpenRouter (`tools/gate1.py`), for 0.0196 US dollars. The module rebuilt from the model's own account got 8 of 9 targets correct, none wrong and one not decided, and its anchor passes. The control, rebuilt from the list of declaration names, got none correct. See `results/gate-1/stage-a/`.
- All grades of Gate 1 are those of grader `239bda5c24a6688e` (design v0.3.12), after the fixes that followed the outside reviews.
- Gate 1, Stage B: the six Phase A items on the same model, for 0.1640 US dollars. Two of the six accounts were refused for copying Lean code. Of the 151 targets of the four rebuilt items, 14 are correct, 123 wrong and 14 not decided, and two of the four anchors pass. The controls got 3 of 200 targets correct. See `results/gate-1/stage-b/`.
- Gate 1, Stage B again with the prompts of design v0.3.4, for 0.2312 US dollars: all six accounts admitted, two after a repair turn. Of the 200 targets, 36 are correct, 16 wrong and 148 not decided, and two of the six anchors pass. The controls got 2 correct. See `results/gate-1/stage-b2/`.
- Gate 2 calibration and low-cost shootout (`results/gate-2/`): `47 / 47` (`100%`) target and `15 / 15` trap survival across cross-family synthetic trials (`0 / 47` on controls), frontier calibration on `M02`, `M03`, and `M07` (`option-a/`), and a four-model low-cost shootout (`shootout-lowcost/`) identifying `deepseek/deepseek-v4.1-flash-1017` (`$0.013` / call) as the Pareto-optimal reformalizer (`40.7%` statement / `33.3%` full on `M02`, `37.2%` statement / `30.1%` full on `M03`, and `88.9%` statement with `0` wrong on `M07`).

## Layout

- `config/`: pins and the ten items with the design's figures.
- `tools/`: the pipeline's scripts and tests; `tools/lean/` holds the Lean tools (`listdecls`, `rtelab`, `rtcheck`).
- `prompts/`: versioned informalization, reformalization and account repair templates.
- `harness/`: generated context and challenge files.
- `results/gate-0/`: generated results, with a SHA-256 manifest.
- `results/gate-1/`: the pilot's model calls, accounts, rebuilds and grades.
- `results/gate-2/`: Gate 2 calibration runs, shootout grades and cost/coverage summary.

## Documents

- `docs/design.md`: the design, currently v0.3.12.
- `docs/equivalence.md`: when a rebuilt declaration counts as the same, for review.
- `docs/gate-0.md`: the Gate 0 specification.

## Pins

- Proof archive: `leanprover-community/riemann-hypothesis` at `40e56bab026552e089d7afcfeff08d2defb9c005`.
- Lean v4.33.1.
- Mathlib `0df444a360ea`, as pinned by the archive.
- Spine: `dial481/riemann-hypothesis-rosetta` at `c336b98`, file `results/spine.tsv`.
- Dragoman pipeline: `qed-codex/dragoman` at `29afe63`.

## Licence

Code: MIT (see `LICENSE`). Text, including accounts and reports: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
