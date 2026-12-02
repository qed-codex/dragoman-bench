# Gate 0 specification: environment and grader

This document specifies Gate 0 of Dragoman Bench, the round-trip benchmark (Lean → English → Lean), for QED Codex. See `docs/design.md`, sections 2, 3, 5.1 and 7.

Gate 0 makes **no model API calls**. It builds the environment, the generated inputs and the grader, and proves the grader on the original modules and on mutants.

## Rules

- Numbers must be exact. When a figure from the spec differs from a measured count, both values and the cause are recorded. Extrapolations are explicitly labelled with their method.
- Every figure in `results/gate-0/REPORT.md` comes with the command that reproduces it from a clean checkout.
- Repository: `qed-codex/dragoman-bench`. Every commit is authored and committed as `dial481 <248182468+dial481@users.noreply.github.com>`, with no trailers.
- Do not commit build outputs (`.olean`, `.ilean`, export files, caches), secrets, personal names other than cited authors, email addresses other than the noreply address above, or local paths. Generated text inputs (context packs, stripped sources, declaration lists, context and challenge files) are committed, with a manifest.
- Do not modify the proof archive, Mathlib or the Rosetta repository.
- The archive is machine-generated code. Build it inside an isolated container or VM. Network access is allowed only for fetching pinned dependencies and the Mathlib cache, before the build starts.

## Pins

- Proof archive: `https://github.com/leanprover-community/riemann-hypothesis` at `40e56bab026552e089d7afcfeff08d2defb9c005`.
- Lean v4.33.1, matching the archive's `lean-toolchain`.
- Mathlib at `0df444a360ea`, as pinned by the archive's manifest.
- Rosetta (`dial481/riemann-hypothesis-rosetta`) at `c336b98`, for the spine and the file inventory.
- Comparator (`https://github.com/leanprover/comparator`): the `v4.33.0` tag (toolchain v4.33.0; its manifest pins `lean4export` at `15f6055e299ad5b89345e533cc2192f4cc00f659`), with two later commits applied on top: `41a0907` (issue 71, quotient constants checked after replay) and `2312244` (more kernel-primitive constants compared).
- `lean4export` and `landrun`: pinned to revisions compatible with Lean v4.33.1 and recorded in `results/gate-0/REPORT.md`.

## Items

Spine anchors and paths are in Rosetta's `results/spine.tsv` at `c336b98`. Gate 0 builds and grades only the six **Phase A** items: M02, M03, M06, M07, M09 and M10. For M01, M04, M05 and M08, do the source-level steps (step 1) only.

| ID | Spine rank | File | Anchor |
|---|---:|---|---|
| M01 | 1 | `.../IntegralStructures/RowSrc.lean` | theorem `galoisLocalGlobalStrong_recParameter` |
| M02 | 3 | `Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean` | def `GoodCoef` |
| M03 | 14 | `Formalism/SatakeDualWeyl/Statement.lean` | def `hform` |
| M04 | 16 | `Supplements/Kernels/MainTheorems.lean` | theorem `rhOfAll` |
| M05 | 19 | `.../ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean` | theorem `every_character_of_literature_of_vWin` |
| M06 | 97 | `Formalism/RealPlaceAnalysis/StatementE.lean` | def `qdet` |
| M07 | 107 | `.../ToroidalCompactification/BCTools.lean` | theorem `pull_isLB` |
| M08 | 108 | `.../DivisorProofs/ArithHilbertSamuelOfPrincipalisation.lean` | theorem `arithHilbertSamuel_of_principalisation` |
| M09 | 185 | `.../Divisors/T2SpaceGeneralLinearGroup.lean` | theorem `isOpen_KO` |
| M10 | 195 | `.../LocalLanglands/IsRecTOfIsRec.lean` | def `IsRecT` |

Full paths are in the spec's section 1 and in the spine.

## Steps

### 1. Source facts (all ten items, no build)

1. Check each file's SHA-256 against the Rosetta inventory at `c336b98`.
2. Reproduce the spec's per-file figures: lines, bytes, anchor line, project import closure (66,167; 189; 0; 175,178; 151,285; 2; 51; 20,335; 2; 1,063), and the corpus totals (2,556 lines, 186,572 bytes).
3. From the archive's import graph, reproduce the phase unions: Phase A 1,116; B1 20,395; B2 70,203; B3 175,179 project modules, each including the items.

### 2. Phase A build

1. Build the union of Phase A (1,116 project modules) on top of the Mathlib cache, inside the isolated environment.
2. Report wall-clock time, total CPU time, peak memory, disk used, and the hardware and OS (CPU model, cores, RAM, disk type, kernel version). Keep a per-module timing log.
3. Extrapolate the build cost of B1, B2 and B3 from the Phase A timing log. State the method, and label the results as estimates. Do not build Phase B.

### 3. Targets from the compiled environment (Phase A items)

1. For each Phase A item, list the target declarations: every non-private, user-written declaration in the module, in source order, with its kind. Exclude compiler-generated constants (constructors, recursors, projections, `match_` and `proof_` auxiliaries, equation lemmas). Structure fields belong to their structure, not to separate targets. Instances count, named or unnamed.
2. Compare the counts with the spec's source-level counts: M02 27, M03 113, M06 9, M07 18 (plus 6 private), M09 22, M10 11. Report every difference by name.

### 4. Generated inputs (Phase A items)

Build these exactly as the spec's section 2 defines them:

1. `{SOURCE}`: the module text with import lines, comments and docstrings removed.
2. `{DECLARATIONS}`: the target list as `D1. Full.Name (kind)`.
3. `{CONTEXT}`: the context pack, generated from the compiled environment. It lists the project declarations that the module refers to. For each file that owns at least one of them, it includes all of that file's public declarations in source order, with no mark on the used ones and no file paths. M03's pack is empty.
4. `RoundTrip/Context/<ID>.lean`: imports exactly the original module's project imports. It must build.
5. `RoundTrip/Challenge/<ID>.lean`: the original module with every theorem proof replaced by `sorry`. It must build. Never make it importable by a candidate.

Report each pack's size in bytes, characters, and tokens under the `o200k_base` tokenizer (via `tiktoken`), and the same three figures for each `{SOURCE}`. Label the token counts with the tokenizer's name. Other vendors' counts will come from Gate 1 usage data.

### 5. Grader v0

Implement stages 0 to 7 of the spec's section 3 as a fixed, deterministic program. Notes on the parts most likely to go wrong:

- **Stage 0 (account gate).** Implement the copied-run metric and the backtick share now, with the limit as a parameter (starting value 12). Gate 1 calibrates it.
- **Stage 1 (admission).** First fenced block. If the fence never closes, take everything after it and set `truncated`. Import whitelist. Lint for the fatal constructs listed in the spec. `sorry` and `admit` are not fatal.
- **Stage 2 (sandbox).** No network. Mount the toolchain and only the `.olean` files that `RoundTrip.Context.<ID>` needs, read-only. The item's own source and compiled files, and those of every module that imports the item, must be absent. Writes only to a per-trial scratch directory. CPU, memory and wall-clock limits as parameters; propose starting values. Use landrun with the systemd-run guard that Comparator's README describes, or report why you could not. Comparator's own build sandbox grants read access to the whole file system, so it does not meet these mount rules on its own: candidate compiles go through your sandbox first.
- **Stage 3 (status from error recovery, design v0.3.2).** Keep Lean's error-recovered environment: a failed proof becomes a synthetic `sorry` and the declaration stays; a failed statement leaves the declaration out or with `sorry` in its type. Record each target as clean, proof stubbed, sorry, dropped or missing, and record `clean_compile`. (This replaces the source-level stubbing of design v0.3.1.)
- **Stage 4 (merged environment).** Load the original module and the graded candidate into one environment, with every candidate declaration renamed under a fixed prefix. Read the candidate from its `lean4export` output. Never load a candidate's `.olean` files into a grader process. Process targets in the module's dependency order. Before comparing a target, replace each reference to a module-local constant that has already passed with the original constant. A reference to one that has not passed makes the target blocked. Compute S2a (identical kernel terms up to bound-variable names, same universe parameter count and positions; bodies for definitions; parameters and fields in order for structures), S2b (kernel definitional equality within a budget, as a parameter) and S2c (binder annotations position by position). Match unnamed instances by type.
- **Stage 5 (kernel replay, axioms, Comparator strict check).** Replay the candidate's exported constants, renamed, into the Lean kernel in the checker process, separate from the elaboration. Collect each target's axioms with Lean's `collectAxioms`. For a theorem anchor with no stub or `sorry` in its proof, in a file that compiles clean, run Comparator once: challenge file as challenge, candidate file as solution, the anchor as the only theorem target, permitted axioms `propext`, `Quot.sound` and `Classical.choice`. Record the result as `comparator_strict`. It enters no score.
- **Stages 6 and 7.** S4 line ratio and Lean-tokenizer token ratio on the candidate file. S5a Mathlib import relation. S5b Jaccard index of Mathlib modules used by the targets' kernel terms.
- **Records.** One JSON Lines record per trial with the fields in the spec's section 6, and one row per target. Failure codes E0 to E8 as in the spec.

### 6. Comparator behaviour confirmed at Gate 0

The five properties below (`results/gate-0/comparator.json`) are confirmed with a small test project:

1. The pinned build (the `v4.33.0` tag plus the two fixes) works against a v4.33.1 project with the pinned `lean4export`.
2. A run gives one verdict and stops at the first mismatch.
3. Every constant that a target theorem's statement uses must be identical in challenge and solution, body included, unless it is itself a target. A module-local definition rebuilt in a different but definitionally equal form fails the run.
4. Statements are compared by exact equality, including universe parameter names: a solution using `u_1` where the challenge uses `u` fails.
5. `sorryAx` is accepted when it is listed in `permitted_axioms`, since the check is a plain name lookup.

### 7. Acceptance tests

Run the four tests in the spec's section 5.1 on all six Phase A items:

1. **Identity.** Each original module as its own candidate.
2. **Mutation.** Every mutant in the spec's table that applies to the item. For each item, list the mutants applied and the mutants skipped, with the reason. Each mutant must get exactly the listed verdict.
3. **Determinism.** Grade every identity and mutant candidate twice. The records must be byte-identical.
4. **Sandbox.** A hostile file, compiled with the lint switched off, that tries to reach the network, to write outside its scratch directory, and to read the item's source and compiled files. Every attempt must fail and be logged.

Gate 0 passes only if all four pass on all six items.

## Deliverables

In the repository:

- the harness and grader source;
- the generated inputs for the six Phase A items, with a manifest of SHA-256 values for every generated file;
- `results/gate-0/REPORT.md` with: the source facts and their match against the spec; Phase A build figures, hardware and timing log summary; the Phase B extrapolation, labelled as estimates; target counts and differences; pack and source sizes; Comparator pins, its test-suite result, and the five confirmations in step 6; the sandbox mechanism and its limits; the acceptance test results, per item and per mutant; every version (Lean, Lake, Mathlib, Comparator, `lean4export`, landrun, Python, OS); and the commands to reproduce every figure;
- the acceptance-test records as JSON Lines under `results/gate-0/`.

## Out of scope for Gate 0

Model API calls (Gate 1 and Gate 2), synthetic trap evaluation (Gate 2), building Phase B, and changes to the proof archive, Mathlib or Rosetta.
