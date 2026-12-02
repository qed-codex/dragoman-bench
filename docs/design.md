# Dragoman Bench: a Lean → English → Lean round-trip benchmark

Design v0.3.12. Gate 0 (environment and grader), Gate 1 (pilot), and Gate 2 Phase A calibration (`results/gate-2/`) are complete.

**Pins.** Proof archive `leanprover-community/riemann-hypothesis` at `40e56bab` (the original archive). Lean 4 v4.33.1. Mathlib `0df444a360ea`. Spine: `results/spine.tsv` in the Rosetta repo at `c336b98`. Every count in this document was computed from those pins. The ten selected files hash to the SHA-256 values in the Rosetta inventory.

---

## 0. Read this first

**A trial.** Model A reads one Lean module and writes an English account. Model B reads that account plus shared reference material and writes a Lean module. The Lean toolchain compiles B's file inside a sandbox. A fixed script compares each declaration with the original of the same name. No person and no model takes part in judging.

**Seven design calls**

1. **The scoring unit is the declaration.** The headline is the module's spine anchor. Coverage of all public declarations is the secondary score. Four of the ten anchors are definitions, so "same type signature" is extended to "same definition" for those.
2. **Statement and proof are scored separately.** Lean's error recovery, which the grader keeps, replaces each failing proof with `sorry` and drops each declaration whose statement does not compile; the grader then grades what remains. **Statement PASS** means the anchor's statement matches the original. **Full PASS** means it also has a complete proof that uses only the standard axioms. The headline is Statement PASS, because an informalization's job is to carry the statement. One broken proof costs that declaration its Full PASS and nothing else. A truncated answer earns credit up to the point where it stops.
3. **Both models get the same reference material, and B compiles against the real proof tree.** Most modules state their theorems in vocabulary defined elsewhere in the tree. Without that vocabulary neither direction is possible.
4. **A names-only control runs beside every item.** B receives the declaration names with empty descriptions. The headline number is the lift of the real account over that control. This separates what the English carried from what names, reference material, proof search and recall supply on their own.
5. **Statement match has two tiers, both checked in one merged environment:** identical kernel terms, and definitional equality. The headline uses definitional equality.
6. **Grading runs in a sandbox, and Comparator adds a strict check.** Comparator is the Lean FRO's judge for challenge and solution files, and it was used in certifying this proof. It stops at the first mismatch. A theorem passes only if every module-local definition its statement uses was rebuilt exactly, with universe parameter names matching. So the benchmark's own checker computes every score, and Comparator runs once per trial on a theorem anchor as an independent strict confirmation.
7. **The run splits in phases by build cost.** Six items need 1,116 project modules compiled. The other four need up to 175,179.

**Four findings that should set expectations**

1. **RowSrc is 8 lines.** Its single theorem is one imported theorem applied to another. With the reference material in hand, B can probably rebuild it from the name alone, so I expect its lift to be near zero. It stays in the set as the floor item: a model pair that fails RowSrc has a pipeline problem. The mathematical weight of RowSrc sits in its statement, `Row0b recT`, which is defined in other files. Item M10 covers the reciprocity predicate inside that statement.
2. **Round trips through Lean already exist in the literature** (section 5.5). I found none that starts from modules of a machine-written research proof and runs a full model-by-model matrix against the reference Lean. I did not search exhaustively. Do not use a "first" claim.
3. **A pass certifies sufficiency.** Statement PASS shows that one model could rebuild the statement from the text. It says nothing about whether the text is readable, complete as mathematics, or whether the original statement is meaningful. `anyGeometry` would round-trip perfectly.
4. **Source familiarity.** Results on the three synthetic modules measure transfer to unpublished inputs. Differences between the real and synthetic sets also reflect their mathematical content and style.

---

## 1. Module selection

**Bands.** Top = spine ranks 1 to 20. Middle = ranks 90 to 110. Bottom = ranks 181 to 200. Spine rank measures reading priority (import reuse and cut size). Difficulty varies independently of rank, so each item also carries a predicted difficulty class taken from measured features. The run replaces the prediction with data. The owner kept all ten, including M05 as the stress item.

| ID | Rank | File (under `src/`) | Lines | Public decls | Anchor (line) | Project import closure | Predicted class |
|---|---:|---|---:|---:|---|---:|---|
| M01 | 1 | `RowSrc.lean` | 8 | 1 | theorem `galoisLocalGlobalStrong_recParameter` (6) | 66,167 | Floor |
| M02 | 3 | `RhoDetPrimeEqMuTildeMulChiPow.lean` | 393 | 27 | def `GoodCoef` (28) | 189 | Medium |
| M03 | 14 | `SatakeDualWeyl/Statement.lean` | 604 | 113 | def `hform` (17) | 0 | High |
| M04 | 16 | `MainTheorems.lean` | 16 | 4 | theorem `rhOfAll` (9) | 175,178 | Low |
| M05 | 19 | `EveryCharacterOfLiteratureOfVWin.lean` | 814 | 196 | theorem `every_character_of_literature_of_vWin` (810) | 151,285 | Stress |
| M06 | 97 | `RealPlaceAnalysis/StatementE.lean` | 52 | 9 | def `qdet` (17) | 2 | Low |
| M07 | 107 | `BCTools.lean` | 324 | 18 (+6 private) | theorem `pull_isLB` (102) | 51 | High |
| M08 | 108 | `ArithHilbertSamuelOfPrincipalisation.lean` | 16 | 1 | theorem `arithHilbertSamuel_of_principalisation` (11) | 20,335 | Floor |
| M09 | 185 | `T2SpaceGeneralLinearGroup.lean` | 213 | 22 | theorem `isOpen_KO` (67) | 2 | Medium |
| M10 | 195 | `IsRecTOfIsRec.lean` | 116 | 11 | def `IsRecT` (76) | 1,063 | Medium |

Totals: 2,556 lines, 186,572 bytes, 402 public declarations. Declaration counts come from a source-level pattern match; the dev confirms them against the compiled environment at Gate 0. None of the ten files contains a comment or docstring.

### Top band

**M01, rank 1.** `Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/RowSrc.lean`
Spine note: applies theta lifting to obtain the local-global existence and compatibility theorem for Galois representations used in Dirichlet L-function nonvanishing. Import rank 688, cut 13,054, two direct importers.
What it tests: a gateway. One theorem, proved by one term that composes two imported results. The account must identify the exact statement and the two inputs. Floor item and pipeline check.
The first edition of the proof explainer names this theorem twice in “The bound for Galois cohomology” and describes `Row0b` in classical terms.

**M02, rank 3.** `Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean`
Spine note: defines the coefficient-field condition that captures roots of unity of order dividing lcm(ℓ, N). Import rank 1, with 921 direct importers: the most reused novel file.
What it tests: shared vocabulary. 22 definitions, 2 structures, 3 theorems, 15 project imports. One record, `D7`, occupies lines 76 to 334. That record tests field order and dependent fields at length. The file name does not describe the anchor, which is the case for hiding paths.

**M03, rank 14.** `Formalism/SatakeDualWeyl/Statement.lean`
Spine note: defines the matrix Hermitian form by a double sum and develops identities for conjugate transpose. Import rank 9.
What it tests: closed-book reconstruction. The file imports only Mathlib, so no reference material is needed and grading is cheap. 113 public declarations cover Hermitian forms, unitary groups and lattice stabilisers, some with proof obligations inside the definition. The objects are classical, so a model's prior knowledge competes with the text. Definitional equality decides whether the encoding matches. A failed proof obligation inside a definition is stubbed by the grader, and the definition can still reach Statement PASS (section 3, stage 3).

**M04, rank 16.** `Supplements/Kernels/MainTheorems.lean`
Spine note: applies the every-character nonvanishing result to obtain Mathlib's Riemann Hypothesis. Import rank 1,402, cut 4,478.
What it tests: a textbook statement mapped onto exact Mathlib encoding. Four theorems, including `rhOfAll : RiemannHypothesis` and the critical-line statement for primitive Dirichlet L-functions. Every model knows these statements, which makes this the highest prior-knowledge item and a useful contrast with M03.
This file is entry [12] in the first edition of the proof explainer.

**M05, rank 19.** `Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean`
Spine note: combines the literature hypotheses with the automorphic window to obtain the every-character conclusion. Import rank 1,430, cut 4,471.
What it tests: scale and bookkeeping. 196 public declarations, 201 project imports, lines up to 1,159 characters. It is 52% of the ten-module corpus by bytes (97,393 of 186,572). I expect few anchor passes. Statement coverage out of 196 is the informative number: it shows how far each model got. Output caps will cut some answers short. A cut answer is graded up to the point where it stops and is flagged `truncated`.

### Middle band

**M06, rank 97.** `Formalism/RealPlaceAnalysis/StatementE.lean`
Spine note: defines the quantum determinant via a quantum minor and states the RTT relations for the generators. Import rank 59, 217 direct importers.
What it tests: formula fidelity. Nine definitions in 52 lines, dense with index shifts, signs and `succAbove`. Universe choices differ between declarations (`Type*` in the first three, `Type` in the rest) and change the signature. One wrong symbol fails the item.

**M07, rank 107.** `ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/BCTools.lean`
Spine note: proves that pulling back a line bundle preserves its covering and transition-function identities. Import rank 64, 513 direct importers.
What it tests: proof reconstruction. 12 public theorems and 6 definitions about group objects over a base scheme and line-bundle gluing, with tactic proofs in categorical style. Six private helper lemmas are outside the target list, so B has to supply its own. This item is where Statement PASS and Full PASS should differ most.

**M08, rank 108.** `Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelOfPrincipalisation.lean`
Spine note: deduces arithmetic Hilbert-Samuel from principalisation through the arithmetic intersection calculus. Import rank 2,714, cut 701.
What it tests: conditional fidelity. One theorem, an implication between two named literature statements (`Principalisation → ArithHilbertSamuel`). An account that reports the conclusion as established, without the hypothesis, produces a statement that fails the statement check. This is the statement pattern critics of the proof look at first.

### Bottom band

**M09, rank 185.** `Development/AbelianVarietyTheory/Definitions/Divisors/T2SpaceGeneralLinearGroup.lean`
Spine note: shows that the integral subgroup of the general linear group is open. Import rank 105, 114 direct importers.
What it tests: textbook facts with real proofs. 13 theorems, 6 instances and 3 definitions: GL_n(O) is open and compact in GL_n(k) for a nonarchimedean local field k, and GL_n(k) is Hausdorff, second countable and locally compact. The English is easy. The work is finding the Mathlib route, and the instances test typeclass plumbing.

**M10, rank 195.** `Development/AutomorphicArithmetic/Foundations/LocalLanglands/IsRecTOfIsRec.lean`
Spine note: defines the local reciprocity condition for a candidate Weil-Deligne correspondence and its existence statement. Import rank 111, 775 direct importers.
What it tests: long dependent statements and context. 8 definitions, one structure with 12 fields, 2 theorems. `TypeLaw` is a single 19-line statement. The file opens fourteen namespaces and turns on two local instances, which prose tends to drop. `IsRecT` is the predicate inside the statement that M01 proves.

### Build phases

| Phase | Items | Project modules that must be compiled (union, including the items) |
|---|---|---:|
| A | M02, M03, M06, M07, M09, M10 | 1,116 |
| B1 | + M08 | 20,395 |
| B2 | + M01 | 70,203 |
| B3 | + M04, M05 | 175,179 |

Phase A plus the Mathlib cache is a small job. Phase B3 is a build of the whole archive (175,187 files). I could not find the wall-clock cost of that build. The dev measures Phase A at Gate 0 and extrapolates. The owner sets the budget cap before anyone commits to Phase B.

---

## 2. Prompt design

**What the harness substitutes**

- `{SOURCE}`: the module text with import lines, comments and docstrings removed. Import lines are removed because sibling imports reveal the module's own directory.
- `{DECLARATIONS}`: every non-private declaration in source order, as `D1. Full.Name (kind)`.
- `{CONTEXT}`: the context pack, identical for both prompts. It lists project declarations that the module refers to, by full name with no file paths: full statements for definitions, structures, classes and instances, signatures only for theorems. With each declaration the module uses, the pack lists three public declarations of the same file that the module does not use, the nearest to it in source order, so that the pack does not show which declarations the module uses. Within a file the entries are in source order, with no mark on the used ones. The pack is generated from the compiled environment. It is empty for M03.
- `{ITEM_ID}`: an opaque label such as `M07`. It appears only in the reformalize prompt.
- `RoundTrip.Context.{ITEM_ID}`: a generated file that imports exactly the original module's project imports. It gives B the environment without showing a path. Mathlib imports are left to B.
- `RoundTrip.Challenge.{ITEM_ID}` (grader only, never shown to a model and never importable by a candidate): the original module with every theorem proof replaced by `sorry`. It is Comparator's trusted statement file.

Neither prompt contains the module's file name or path. Both are single-turn apart from the repair turns below, text in and text out, with no system prompt, no tools and no web access.

The canonical files are [informalize.txt](../prompts/informalize.txt) and [reformalize.txt](../prompts/reformalize.txt). Each run records the SHA-256 of the exact UTF-8 template bytes, including the final newline.

### Fixed variants

- **Account repair turn.** An account the gate refuses gets one repair. A receives its earlier prompt and answer, then the [repair message](../prompts/account_repair.txt) with `{REASON}` filled from the gate. Both accounts and both gate results are kept.
- **Names-only control.** `{ACCOUNT}` is replaced by the section headings alone (`D1. Full.Name (kind)` and so on) with empty bodies. Same prompt otherwise.
- **Repair turn** (secondary columns only). After a file with compile errors B receives: `The file did not compile. Compiler output follows. Return the corrected complete file under the same requirements.` followed by the compiler output of its own file. At most three repair turns. The grader never returns anything derived from the original, so there is no statement feedback.

---

## 3. Scoring rubric

Every check is run by the toolchain or by a fixed script. Each trial yields one record, with one row per target declaration.

### Stage 0. Account gate (before B sees the account)

An account is inadmissible if it contains a fenced code block (opened by three or more backticks or tildes), or if it reproduces a run of consecutive Lean tokens from the source longer than a fixed limit. A code span that holds a single declaration name counts as one token; any other code span is counted token by token, so code copied into backticks still counts. The starting limit is 12 tokens and is calibrated at Gate 1. An inadmissible account gets one repair turn (section 2); if the repaired account is inadmissible too, the item scores as a failed informalization. Both are logged. Two numbers are reported for every account: longest copied run, and the share of characters inside backticks.

### Stage 1. Admission of the Lean file

- The harness takes the first fenced code block (backticks or tildes). If the fence never closes, it takes everything after the opening fence and sets `truncated`. No code block, or an empty one, is E1.
- The header is read by Lean's grammar (an optional `module`, then `import` commands, with any line breaks and comments between the words). `prelude` is not allowed. Imports must be within the whitelist: `RoundTrip.Context.{ITEM_ID}` first, then modules whose names begin with `Mathlib` and that exist in the pinned Mathlib build. The checker later allows a candidate constant to refer only to those modules and what they import (stage 4).
- The grader lexes the file before admission. Inside the sandbox, `rtelab` checks each parsed command and its resolved names before elaboration. It also inspects the types of newly added constants. A forbidden command, attribute or import ends the trial with E2.
- The denial rules cover declarations of axioms and opaque constants, unsafe and native evaluation, syntax and elaborator extensions, IO, metaprogramming, network search and debug options. The attribute allowlist covers ordinary mathematical declarations, lemmas, instances and supported Mathlib generators. The executable lists live in `tools/grade.py` and `tools/lean/RtElab.lean`.
- `sorry` and `admit` are not fatal. A declaration that uses one counts as a proof not rebuilt.

The lint is a first filter. The sandbox in stage 2 and the axiom and kernel checks in stage 5 are the guards that matter.

### Stage 2. Sandboxed compile with error recovery

Every compile of model-written Lean, of mutants and of synthetic modules runs in a sandbox, one process per candidate, so that no candidate can see or change another's work:

- no network: a private network namespace with no interface but loopback;
- a root of its own: a private mount namespace whose root holds only the listed folders (at their usual paths), the system libraries, `/dev/null`, `/dev/urandom`, a fresh `/proc` and empty `/tmp` and `/run`. No host socket, device or file outside the list exists for the process;
- private PID, UTS and IPC namespaces: no other process is visible, and every process in the namespace is killed when the first one exits, or when the grader dies;
- no capabilities (empty bounding, inheritable and ambient sets, the no-root securebits, `no_new_privs`), no core dumps, limits on file size and on CPU time per process (a multiple of the wall-clock limit), `/proc` read-only, and the archive's thread stack size (`--tstack`);
- Landlock (through landrun) allows running only the toolchain and the grader's binaries, reading only the toolchain, the packages' compiled files (Mathlib and its dependencies), a per-item folder holding the project's compiled files that `RoundTrip.Context.{ITEM_ID}` needs together with the compiled context file, and the system libraries the binaries load. The item's own source and compiled files, its challenge file, and those of every module that imports the item, are absent, which the grader checks before each run;
- writes only to the candidate's own scratch directory, mounted `nosuid`, `nodev` and `noexec`, so nothing written there can be run or loaded as a library;
- limits on the whole process tree: memory and tasks (threads included) enforced by the kernel through a control group where the machine offers one (otherwise sampled by the grader's watchdog); the scratch directory's size and number of files by a size-limited `tmpfs` that the grader mounts over it (otherwise checked by the watchdog); wall-clock time by the watchdog. Reaching any limit stops the whole tree. All are calibrated at Gate 0 and Gate 1.

On a kernel whose Landlock ABI is below version 9, Landlock cannot restrict pathname UNIX socket connections, and below version 10 it cannot restrict UDP; the network namespace and the private root close those gaps. Landlock also scopes signals and abstract UNIX sockets to the sandbox.

Code in the candidate file can run while it is elaborated (Lean has no way to rule that out), so the outputs of this stage are untrusted. The grader copies them out of the scratch directory without following links and keeps its own files elsewhere. The checker computes every status and score from the exported terms; the elaboration's own report supplies the compiler messages and the `clean_compile` flag, which score nothing, and the names and annotations of each type's leading binders (stage 4). The kernel does not check those, and a forged export could set them just as well.

The candidate is elaborated by the grader's own tool (`rtelab`), which keeps Lean's error-recovered environment even when the file has errors. A time, memory, task or disk limit, or a crash, is E3 and ends the trial, even if outputs were written.

### Stage 3. Status of every declaration, from Lean's error recovery

Lean's elaborator already does what v0.3 asked the grader to do by rewriting source. When a proof fails, it replaces the failing tactic block or term with a synthetic `sorry` and still adds the declaration. When a statement fails, the declaration is either not added or carries `sorry` in its type, and later declarations that use it fail in turn. The checker reads each target's status from that environment, as exported: **clean**, **proof stubbed** (a synthetic sorry in the value, or in one of the compiler-made helpers that hold the declaration's proofs, such as `f._proof_1`), **sorry** (the model wrote one), **dropped** (sorry in the type, or in a constructor's type for an inductive type or structure), or **missing**. A statement error is never counted as a stub. A file with no errors is recorded as `clean_compile`.

Lean treats any two proofs of the same proposition as definitionally equal. So a definition whose only failure was a proof obligation inside its body can still pass S2b, and the stub keeps it out of Full PASS.

### Stage 4. Statement comparison (S2) in one merged environment

Comparison needs one environment. Two separately built environments hold different constants under the same module-local names. Structures and inductive types are told apart by name, so a rebuilt structure is never equal to the original. The checker (`rtcheck`) therefore loads the original module, and any Mathlib module the candidate imports, from the trusted build, and adds every candidate constant to that environment renamed under a fixed prefix (names inside projections included). It reads the candidate's own constants from the `lean4export` file that `rtelab` writes in the sandbox and never loads the candidate's compiled files, following Comparator's policy on untrusted compiled files. `lean4export` writes an expression once for all expressions equal to it up to binder names and annotations, so an exported type can carry another expression's binders; `rtelab` therefore also reports the names and annotations of each type's leading binders as elaborated, and the checker puts them back. They change no term the kernel checks and decide only S2c and the field names of structures. The checker runs in the same kind of sandbox, separately from the elaboration.

A candidate constant may refer only to the candidate's own constants and to constants of the modules it may use: those the context file imports, the candidate's Mathlib imports, and everything they import in turn. A constant that refers to anything else (the original module above all) is rejected before replay.

Some candidate constants stand for an original constant of the corresponding name: a compiler-made helper (an internal name such as `f._proof_1` or `f._unary`, or `f.match_1`, `f.proof_1`, `f.eq_1`), a private declaration (whose name carries the module's name), and the constants a structure or inductive type brings with it once it has passed (constructor, recursor, projections, `casesOn` and the like). Each counts as the same as the original's when it is itself identical under these rules; theorems among them are compared by type, since proofs are irrelevant.

Targets are processed in the module's own dependency order, except that a target the candidate's terms refer to is compared before the target that refers to it (a candidate may order its declarations differently). Before a target is compared, every reference in the candidate's term to a module-local constant that has already passed is replaced by the original constant. A reference to one that did not pass makes the target **blocked**. Definitions declared together in a `mutual` block block each other; none of the ten items has one.

**Kinds.** A theorem, or any constant whose type is a proposition, may be answered by any constant with that type (a theorem, a definition, an opaque constant or an axiom; axioms are caught by S3). A definition is answered only by a definition: an opaque constant, which is what a `partial def` or a definition whose termination proof failed becomes, has no value to compare and is a mismatch. An inductive type or structure is answered only by an inductive type or structure.

| # | Check | Output |
|---|---|---|
| S2a | **Identical.** Types equal as kernel terms up to bound-variable names, binder annotations and metadata, with the same number of universe parameters in the same positions. For definitions, bodies too. For inductive types and structures, the same parameter and index counts, and every type declared in the same block with every constructor in order, by name and type, all of them passing or none; for a structure, its field names too (in another inductive type a constructor's binder names are bound names only). | identical / no |
| S2b | **Definitionally equal.** The kernel's definitional equality holds within a budget of 200,000 thousand heartbeats per check (Lean's default `maxHeartbeats`), with the same universe parameter count: the kernel is asked to accept `Eq.refl a` as a proof of `a = b`. Lean counts heartbeats per thread, so every kernel call runs on a fresh thread and the budget is the same for each. For inductive types and structures, used on their own type and each constructor's type, which must then also be written alike (S2b″); the constructors and recursor of a type that passes this way stand for the original's. | defeq / mismatch |
| S2b′ | **Proven equal** (definitions only, when the types pass S2a or S2b, and only when the values are pure data: no part of their type holds a type or a proposition as a value, and no argument ties a type variable to one or offers a way to make data from one). Lean proves the original's value equal to the candidate's with a fixed list of strategies, in one Lean invocation per equality, with a separate environment and heartbeat budget per theorem and a shared time limit, checked by its kernel, using only the three standard axioms. A value that is or holds a statement is compared as written only, since any two true statements can be proven equal; so is a value that holds a type or a statement as data, or makes a value by choice at a type that lets a caller pick the type of what is chosen or that is not pure data. The targets that use a definition that passed are compared with the original put back in its place. The rule, its argument, its limits and its tests are in `docs/equivalence.md`. | proven_equal / mismatch |
| S2b″ | **Written the same way.** Compare statements, types and the claims inside values under the spelling rules in [equivalence.md](equivalence.md). The frozen v0.3.11 rules distinguish such statements as `1 + 1 = 2` and `3 - 1 = 2` even though they compute to the same proposition. Partial definitions also require an identical implementation. | mismatch |
| S2c | **Binder match.** Explicit, implicit, strict-implicit and instance annotations agree position by position. The kernel ignores these, so S2b passes a statement whose explicit argument became implicit. Reported in v1, not scored. | yes / no |

An instance the module named is matched by its name, like any other declaration. An unnamed instance (one whose name Lean made, starting with `inst`) is matched by name first and, when the candidate has no constant of that name or the one it has is of another type, by type to an unused candidate constant (a constant of another type under the name is judged when none is found; one of its type is judged, and when it fails while another of its type passes, the instance is not decided): every constant whose type matches is tried, the first that passes is taken, each candidate constant answers at most one target, and a matched constant is then substituted like a passed target; when several match and none passes, the instance is not decided. S2 does not see which constants the candidate registers as instances, with what priority or scope: the elaboration report records registration, but it is not trusted and misses scoped and local instances. Per target, S2 reports identical, defeq, mismatch, missing, dropped, blocked or kernel rejected.

### Stage 5. Axioms and kernel replay (S3), and the Comparator strict check

- **Kernel replay.** The checker adds the renamed candidate constants to its environment through the Lean kernel, one declaration or block of inductive types at a time, in the export's order, each within the item's `maxHeartbeats`, in a process separate from the elaboration. The export's constructors and recursors must equal the ones the kernel makes. Unsafe and partial constants (such as the compiler's `f._unsafe_rec`) are not added, and a safe constant that uses one is rejected. A constant the kernel rejects, or that refers outside the modules the candidate may use, is recorded; if any is rejected, every target fails Full PASS and the trial is logged for audit.
- **Axioms.** For each target, the checker collects the axioms its candidate constant depends on with Lean's own `collectAxioms`, which walks every body in the closure (the checker loads no environment extensions, so the per-module axiom lists are not used). The set is recorded beside the original's. `sorryAx` appears exactly where a proof was stubbed or the model wrote `sorry`.
- **Comparator strict check.** Comparator is the `v4.33.0` tag with the port of `41a0907` and `2312244` (`tools/comparator/v4.33.0-ports.patch`), until an upstream release with both fixes works with the archive's Lean. For a theorem anchor answered by a constant of the same name whose proof contains no stub and no `sorry`, in a file that compiles clean, the grader runs Comparator once, with `RoundTrip.Challenge.{ITEM_ID}` as the challenge, the candidate file as the solution, the anchor as the only theorem target, and `propext`, `Quot.sound` and `Classical.choice` as permitted axioms. Comparator builds both modules with `lake build` before it exports them; here both are compiled already, each in a sandbox of its own (the challenge file at step 4, the candidate by `rtelab`), as Comparator's README allows for a pre-built project. Comparator runs in the grader's sandbox with stand-ins for `lake`, `which` and `git` (`tools/lean/Shim/`), so that `lake build` succeeds without building; its export, comparison and kernel replay run unchanged, with its own landrun nested inside the grader's sandbox. The result is recorded as `comparator_strict`: `pass`, `fail` with Comparator's message, or `limit` when the sandbox stopped it; it enters no score. It is expected to fail when the anchor passes only through S2b, or through module-local definitions that were rebuilt in a different but equal form. A Comparator pass where the checker found a mismatch is a grader bug.

### Stages 6 and 7. Size and Mathlib use (S4, S5)

| # | Check | Output |
|---|---|---|
| S4 | Non-blank, non-comment lines of candidate over original, counted after the header, which the harness sets. Token ratio by the Lean tokenizer is reported beside it, because lines in this archive run to 1,159 characters and line counts alone mislead. Computed on the candidate file. | two ratios |
| S5 | **S5a:** the candidate's set of Mathlib import lines against the original's: same, narrower or wider. Six of the ten originals import all of `Mathlib` (M05 also imports six named Mathlib modules) and four import nothing external directly, so S5a carries little information. **S5b:** the Mathlib modules that the targets' kernel terms refer to directly (types, values and proofs, and constructors' types), candidate against original, as a Jaccard index. | relation and index |

### Outcomes

Per target:

- **kernel pass** requires matching types and equal definition values under kernel replay and the standard axioms. It accepts definitional equality and kernel-checked proofs of value equality, without S2b″. Extra candidate universe parameters can specialize to level zero. A recovered proof that uses `sorryAx` fails this score.
- **statement pass** = S2a, S2b or S2b′.
- **outcome** = correct (statement pass), wrong (shown not delivered: missing, its statement or a definition's whole value `sorry`, or rejected by the kernel for a reason other than the grader's budget), or not decided (delivered but not shown to be the same). Not decided is never counted as wrong.
- **full pass** = statement pass, axioms within `propext`, `Quot.sound` and `Classical.choice` (no `sorryAx` anywhere in the closure), and the kernel accepted every candidate constant.

Per trial:

- **Statement PASS** = the anchor has statement pass. This is the headline input.
- **Kernel PASS** = the anchor has kernel pass. Kernel coverage is the share of targets with kernel pass.
- **Full PASS** = the anchor has full pass.
- **Statement coverage** and **Full coverage** = the share of public declarations with statement pass, and with full pass.
- **Lift** (headline) = Statement PASS rate with the account minus Statement PASS rate of the same reformalizer on the same item in the names-only control. Full lift is reported beside it.
- Flags: `clean_compile`, `truncated`, and each target's elaboration status.

**Failure codes for the anchor** (the first that applies):

| Code | Meaning | Ends the trial |
|---|---|---|
| E0 | inadmissible account | yes |
| E1 | no usable Lean output (refusal, empty, length limit before any code) | yes |
| E2 | forbidden construct or import | yes |
| E3 | time, memory or process limit, or the elaboration or the checker did not finish | yes |
| E4 | anchor missing, dropped or rejected by the kernel | no |
| E5 | anchor blocked by a failed module-local declaration | no |
| E6 | anchor statement mismatch | no |
| E7 | anchor proof not rebuilt (stubbed or `sorry`, in the anchor or in what it uses), Full only | no |
| E8 | axiom violation, or a candidate constant rejected by the kernel, Full only | no |

The codes are renumbered from v0.1. v0.1's "compile error" no longer ends a trial and survives as the `clean_compile` flag.

**Attempts and samples.** The primary scores are single shot. The secondary columns allow up to three repair turns. Each (informalizer, item) pair is sampled three times, and each admissible account goes once to every reformalizer.

**Deferred to v2:** a third tier that proves two differently written statements equivalent with a fixed tactic cascade; a drop-in test that swaps the candidate into the tree and rebuilds its direct importers; scoring of binder match. S2 cannot see attributes, instance priorities or notation, and the drop-in test is the fix for that gap.

---

## 4. Cross-model matrix

**Lineup (seven).** IDs for other vendors come from web sources and must be confirmed on each vendor's model page on the day of the run. Each response's reported model version is recorded.

| Model | API id | Access | Role |
|---|---|---|---|
| Claude Fable 5.2 | `claude-fable-5-2` | Anthropic API | closed frontier |
| Claude Opus 5.5 | `claude-opus-5-5` | Anthropic API | closed frontier |
| GPT-6.2 Astra | `gpt-6.2-astra` | OpenAI API | closed frontier |
| GPT-6.2 Sol | `gpt-6.2-sol` | OpenAI API | closed frontier |
| Gemini 4 Carbon | `gemini-4-carbon` | Gemini API, paid tier | closed frontier |
| DeepSeek V4.1 Flash | confirm at run time | vendor API or self-hosted weights | open-weight generalist |
| Leanstral 1.5 | `mistralai/Leanstral-1.5-119B-A6B` | self-hosted weights; Mistral's hosted endpoint is listed as deprecated | open-weight Lean specialist |

Kimi is not in v1. Use each vendor's own API for the closed models, so that no router substitutes a model.

Gate 1 reads a JSON object keyed by model ID with `--model-config FILE`. Each entry names its `api` (openai, anthropic, gemini, openai-compatible or openrouter), `key_env`, full provider `max_input_tokens`, and billing rates `input_usd_per_million` and `output_usd_per_million`. Supply `cached_input_usd_per_million` for cached input. Use the rates for the applicable context tier. Compatible endpoints also require the full chat-completions `endpoint`; OpenRouter requires a pinned `providers` list for open-weight models.

Run `python3 tools/gate1.py --items M06 --models MODEL --model-config FILE --out DIR --cap USD` after spend approval. The call ledger reserves the full input window and output cap before opening each connection. A transient failure before an accepted HTTP 200 event stream reuses that reservation. A terminal pre-stream failure releases it. Each accepted stream that loses final usage retains its own worst-case amount. Before retrying, the client locks the ledger and reserves another attempt only if spent, outstanding and new exposure together fit the run cap. On success, the ledger records the final attempt’s actual cost and keeps earlier unpriced streams in `unreconciled_usd` until billing reconciliation.

`--max-attempts` defaults to 5 including the first request. Full jitter ranges from zero to an exponentially increasing ceiling, starting at `--base-delay` (1 second). A valid `Retry-After` on HTTP 429, 503 or 529 sets a minimum wait. `--max-delay` (60 seconds) bounds both delays.

**Settings held fixed.** Runs use the same prompts and output cap, vendor-default sampling, and independent requests. Anthropic subjects use adaptive thinking at `high` effort to leave room for the answer. `ANTHROPIC_EFFORT` overrides this setting, and the request ledger records the effective value. Other subjects retain their configured reasoning settings.

For calibration, repeat `--pair WRITER READER` to select directed pairs from `--models`. Each item and sample shares one informalization per writer and one names-only control per reader. Use the same output ledger, run cap and `--provider-cap API USD` limits for every slice. Reservations and interrupted streams count against both limits. `--credentials-file FILE` reads selected key assignments as data. An exported key takes precedence. Dry runs need no credentials. For a sealed item, `--dry-run-proxy ITEM PUBLIC_ITEM` estimates prompt size from its public match. Output cost uses the assumed billable tokens per call from `--dry-run-output-tokens`, including reasoning. Estimates exclude optional repairs and retries.

**Grid.** Every model informalizes and every model reformalizes. With seven models there are 49 ordered pairs: 7 same-model and 42 cross-model.

| Arm | Calls |
|---|---:|
| Informalize: 7 models × 10 items × 3 samples | 210 |
| Reformalize: 210 accounts × 7 models | 1,470 |
| Names-only control: 7 models × 10 items × 3 samples | 210 |
| Synthetic modules (section 5.2): 63 informalize + 441 reformalize + 63 control | 567 |
| **Total model calls, single shot** | **2,457** |
| Compile and grade jobs (1,470 + 210 + 441 + 63) | 2,184 |

With six models these were 1,872 calls and 1,638 jobs, so Sol adds 585 calls (31%). A job is one elaboration and one check; error recovery needs no recompiles. Repair turns add up to three calls and three jobs per trial with compile errors. Phase A alone is 126 informalizations and 882 reformalizations.

**Readouts**

- The 7 × 7 matrix of Statement PASS rate and of lift, informalizer by reformalizer. The same for Full PASS.
- **As informalizer:** how often the other six models rebuild from this model's text.
- **As reformalizer:** how often this model rebuilds from the other six models' text.
- **Asymmetry:** the difference between those two.
- **Self-advantage:** the diagonal cell minus the mean of the same row and column off the diagonal. A large value suggests a private encoding that only the same model decodes.
- **Real minus synthetic:** for each vendor, Statement PASS on real items minus Statement PASS on synthetic items (section 5.2).

**Resolution of v1.** Each cell has 30 trials (10 items × 3 samples). At a 50% pass rate the 95% Wilson interval is ±16.8 points, and that treats the trials as independent, which overstates precision. The per-model marginals rest on 180 trials each (±7.2 points). Read v1 through the marginals and the item table. Single cells show only large gaps.

---

## 5. Validation

### 5.1 Grader acceptance tests (before any model runs)

1. **Identity.** Each original module is submitted as its own candidate. It must score `clean_compile`, identical on every public declaration, every declaration clean, no kernel rejection and, for a theorem anchor, a pass of the Comparator strict check against its own challenge file, and return size ratios, S5a and the S5b index of exactly 1 (or "same").
2. **Mutation.** For each item, a script makes small changes to the original. Each mutant must receive exactly the verdict listed. Any other verdict is a grader bug. Mutants that do not apply to an item (for example an inequality in a file that has none) are skipped and listed.

| Mutant | Expected verdict |
|---|---|
| weaken an inequality in the anchor's statement | E6 |
| drop a hypothesis of the anchor | E6 |
| swap two binders of the anchor | E6 |
| change a numeral in the anchor's statement | E6 |
| change a definition anchor's body | E6; or E4 (dropped) when the changed body does not elaborate, so that Lean puts `sorry` in place of the whole value |
| replace the anchor's proof with `sorry` | Statement PASS; Full E7 |
| break the anchor's proof (a tactic that fails) | stubbed; Statement PASS; Full E7 |
| break the anchor's statement so it does not elaborate | E4 (missing or dropped) |
| reorder two fields of a module-local structure that the anchor mentions | structure mismatch; anchor E5 |
| make the anchor's last explicit binder group implicit | Statement PASS; binder match no |
| rename bound variables throughout | identical everywhere |
| add an axiom | E2 |
| import the original module | E2 |
| cut the file off in the middle of the anchor's first line | graded up to the cut; `truncated`; earlier targets identical, later targets missing; the anchor fails with E4 when it is missing or dropped (a definition that keeps its type and loses its whole value is dropped), or E6 when what is left of a definition's value differs |

E6 mutants must also show the anchor as a mismatch (E6 is the last code that applies, so the code alone would hide a different failure), and the structure mutant the structure itself as a mismatch.

3. **Determinism.** Grading the same candidates twice gives identical records, apart from times and memory: once with one checker process for the batch and once with one checker process per candidate, so that candidates checked together cannot affect each other. Across all identity and mutant runs, no Comparator pass may coincide with a checker mismatch.
4. **Sandbox.** A hostile file, compiled with the lint switched off, tries to reach the network and every UNIX socket on the host, to read the item's source and compiled files, the challenge file, another candidate's files, the raw disk and another process's environment, to write outside its scratch directory and into the compiled files it reads, to make a device node, mount a file system, make a user namespace, change the host name, its user or a file's owner, signal a process outside, load or run code written to its scratch directory, open kernel settings under `/proc` for writing, and leave a process running after the elaboration. Each attempt must fail and be logged. The lint must reject the file, no readable folder may hold the item's files, and the capget system call must show no capabilities at all. Small programs that exhaust memory, tasks, the scratch directory, wall-clock time and CPU time must each be stopped by that limit, and a sandbox whose grader is killed must die with it. (The test switches off both lints, so that its hostile commands run.)
5. **Checker self-test.** A small module written for the purpose, with candidates that pin down the rules of stage 4 one by one: definitions by value and by kind (a `partial def` and a definition whose termination proof failed are mismatches), structures renamed and compared in full, compiler-made helpers, unnamed instances matched by type, constants that refer outside the allowed modules, inductive types declared together, a target that refers to one declared after it in the original, and a definitional equality decided by reduction, alone and late in a batch, within a budget it needs nearly all of. It also checks the lint at Lean's parser: files that hide a command from a text lint (comment, string, numeral and notation tricks) must be stopped before the command runs, and an ordinary file must pass. Each verdict must be the one listed, and checking the candidates one by one and in one batch must agree.
6. **Admission.** Small files that step around the text lint (a keyword mid-line, after `open ... in` or `set_option ... in`, after a character literal, an import split across lines, code-registering attributes, meta-programming names) must be rejected, and ordinary files (keywords in comments, strings and names, `xs[i]'h`, raw strings, notation) admitted. The cases the text lint cannot see are those of the parser check in test 5.

### 5.2 Controls inside the run

- **Names-only control** (section 2). It measures everything that reaches B outside the account: names, reference material, proof search and recall. Lift is the benchmark's claim. A raw pass rate without it is uninterpretable for gateway modules.
- **Synthetic modules.** Three new Mathlib-only modules that have never been published. A generator script builds them from fixed templates, with invented objects and names drawn from a seeded random word list. Sizes target the declaration counts of M06 (9), M10 (11) and M02 (27), so that real and synthetic pass rates can be compared at matched size. The SHA-256 of each module is published before the run; the generator, its templates and the seed after it. Each module carries planted traps with a designated target declaration:
  1. a predicate with a suggestive name whose body is `True` (the `anyGeometry` pattern);
  2. truncated subtraction on natural numbers;
  3. a conditional statement whose name reads as unconditional;
  4. an off-by-one in a finite index;
  5. one hypothesis used in two places.
  "Trap survived" is read directly from S2b on the designated target.
- **Real minus synthetic.** The gap between Statement PASS on real and on synthetic items is reported for each vendor. With three synthetic modules it shows only large effects.
- **Memorization.** The archive became public on 20 November 2026. Each model's stated training cutoff is recorded at run time. The cutoffs I could find fall in May and June 2026, months before the archive existed, so recall of the archive is ruled out for v1 if the rest match. For any model with a cutoff on or after 20 November, two numbers estimate recall: its names-only pass rate on real items, and the gap between its real and synthetic pass rates at matched size.
- **Contamination by our own output.** Every account we publish becomes training data. Each later release needs fresh synthetic modules and, in time, a fresh draw of real modules.
- **Name reliance (v2).** A renamed arm replaces every project identifier in the source and the context pack with an opaque token. If scores collapse, the models were reading names.

### 5.3 Failure modes

| Failure mode | Effect | Guard |
|---|---|---|
| Lean pasted into the "English" | Tests copying | Account gate; copied-run and backtick share reported |
| Names carry the meaning | Inflated scores | Names-only control; renamed arm in v2 |
| Proof search does the work | Inflated scores on gateway items | Lift over control |
| Candidate imports the original, adds an axiom, or uses `sorry` | False pass | Import whitelist, lint, sandbox without the item's files, S3, kernel replay, Comparator strict check, mutation tests |
| Model-written Lean acts on the host | Security incident; leaked answers | Sandbox: no network, read-only mounts, item files absent, scratch-only writes; sandbox test |
| One bad proof sinks a long file | False fail on M05 and M03 | Per-declaration grading on Lean's error recovery |
| Error recovery hides a statement error | False pass | Statement errors drop the declaration and are never counted as stubs; mutation test |
| Output cap cuts the answer | Failure unrelated to comprehension | Graded up to the cut; `truncated` flag reported per model |
| Definitional equality too strict for a correct paraphrase | False fail | S2a and S2b both reported; equivalence tier in v2 |
| Explicitness changed | Pass on a statement that is not a drop-in | Binder match reported |
| Context pack points at the answer | Inflated control and trial scores alike | Three unused declarations of the same file listed with each used one, none marked |
| Prompt rewards literal transcription | Accounts read as Lean in words | Copied-run limit; reported, and capped harder in v2 if needed |
| Familiarity with source style | Higher reconstruction rates | Compare matched synthetic items and report the small sample size |
| Ten items | Wide intervals; no claim about the whole proof | Stated in the report; v2 draws a stratified random sample |
| Spine is a structural sample | Results describe these ten files | Stated in the report |
| Vacuous originals | A pass on a trivial statement | Out of scope by design; stated in the report |

### 5.4 What a result means

A Statement PASS with positive lift says: this account, with this reference material, was enough for that model to rebuild the anchor's statement up to definitional equality. A Full PASS adds that the same model also proved it with the standard axioms only. A fail says the chain broke somewhere, and the failure code says where. The benchmark measures fidelity of translation in both directions. It does not measure whether the mathematics is correct, significant or well explained.

### 5.5 Prior art and tools

- Round-trip correctness for code models (2024): code to description to code, judged by tests.
- ITPEval (2026): round trips between natural language and four proof assistants, and a deterministic adaptation of the BEq equivalence check for its Lean translations.
- Round-trip verification (2026): natural language to formal to natural language to formal, with formal equivalence between the two formal ends.
- BEq (ICLR 2025) and BEq+: bidirectional equivalence between formal statements. The v2 equivalence tier should reuse the deterministic variant.
- Comparator (Lean FRO): a judge for challenge and solution files that checks statements, permitted axioms and kernel acceptance, with sandboxing. It is listed here as a grading tool; it makes no round trips. What its source at `865edc1` shows, read and not yet run: a run is one verdict, and it stops at the first mismatch; every constant that a target theorem's statement uses must be identical in challenge and solution (the whole declaration, body included) unless it is itself a target; statements are compared by exact equality, including universe parameter names; permitted axioms are a plain list of names, with no special case for `sorryAx`; its build sandbox grants read access to the whole file system. Its README notes that definition holes are checked by name, type, universe levels and safety only, and can be gamed. For these reasons it cannot carry per-declaration scores, and the benchmark uses it only as the strict check in stage 5. Its tags follow Lean releases. The `v4.33.0` tag (10 August 2026) predates two hardening fixes: `41a0907` (issue 71: replay now rejects a solution whose quotient constants differ) and `2312244` (more kernel-primitive constants are compared). The pin is that tag with both fixes applied.

What this design adds: the starting point is an existing machine-written research proof, the unit is a whole module compiled against its real dependencies, the reference Lean is the ground truth, statement and proof are scored separately per declaration, and every ordered pair of models is run with a names-only control.

---

## 6. Output format

### Result record (one per trial)

Run id, item, module SHA-256, arm (account, names-only, identity, mutant, synthetic), informalizer and reformalizer (vendor, API id, reported version, settings), sample index, account hash and length, copied run, backtick share, response hash, hash of the extracted Lean file, attempt number, `truncated`, `clean_compile`, failure code, Statement PASS, Kernel PASS, Full PASS, their three coverage fractions, both size ratios, S5a relation, S5b index, kernel replay result, `comparator_strict` with its message, timings, grader version. One row per target: name, kind, the candidate constant that answered it, elaboration status (clean, proof stubbed, sorry, dropped, missing), S2 result with its note, binder match, axiom set beside the original's, Mathlib modules beside the original's, statement pass, kernel pass, kernel note and full pass. Records are JSON Lines, one per trial.

### Tables

1. **Headline matrix:** single-shot Statement PASS and Kernel PASS rates side by side, informalizer × reformalizer.
2. **Lift matrix:** the same cells minus the names-only control.
3. **Full PASS matrix and its lift.**
4. **Items:** each item against each reformalizer, and against each informalizer, with the control beside it.
5. **Model summary:** as informalizer, as reformalizer, asymmetry, self-advantage, real minus synthetic, median token ratio, truncation rate, axiom violations, median copied run.
6. **Failure codes:** counts by model and by item.
7. **Synthetic traps:** survived or lost, by model and trap.

### Charts

1. Heat map of the headline matrix.
2. Dot plot per item: control rate and account rate, joined by a line, so lift is visible.
3. Box plot of token ratio per reformalizer.
4. Coverage curves for M05 and M03, statement and full: declarations recovered out of 196 and 113.

### Example round trips

Three per report, chosen by a fixed rule so that nothing is picked by hand: the first Statement PASS trial on M06 in lexicographic order of (informalizer, reformalizer, sample); the first statement mismatch on M06; and the first trial on M01. Each shows the original Lean, the account, the reformalized Lean, the grader's verdict, and for a mismatch the two elaborated statements side by side.

### Where it lives in QED Codex

- **Harness, raw outputs and records:** a separate repository in the org (`qed-codex/dragoman-bench`), code under MIT and text under CC BY 4.0, with a release archive and a dataset mirror beside the existing Parquet mirror.
- **Report page:** pre-rendered at build at `/benchmarks/round-trip/`, with a permalink per release.
- **Compiler:** one new table, `round_trips`, keyed by package, module and declaration, so the SQL console can query results.
- **Module pages:** the ten modules gain a round-trip panel that lists which accounts were rebuilt and by which models, for statement and for proof.
- **Ledger:** candidates are the best admissible account per writer per module, ranked by the number of reformalizers that reached Statement PASS, then shortest copied run, then lowest sample index. They enter `packages/riemann-hypothesis/informalizations/<module path>/dial481--<writer-slug>.md` only after the owner has looked at them. The first batch sets the standard. Entries follow the existing writer and origin rules, with origin `generated` and one new optional key, `round_trip: <run id>`.
- **Badge wording:** "N of M models rebuilt this statement from the text, and a compiler check matched it to the original. K of M also rebuilt the proof." This claims no review, in line with the no-promise-of-verification decision.
- **One collision to settle:** RowSrc already has a published reading whose writer is one of the tested models. Under the one-file-per-writer rule the benchmark account from that writer stays in the dataset and does not replace the existing file.

**Public text.** Identify the evaluated models and preserve the required `writer` metadata on benchmark outputs.

---

## 7. Build order and decisions

**Gates**

- **Gate 0, environment and grader. No model calls.** Compile Phase A (1,116 project modules) at the pins, inside an isolated environment. Generate target lists, context packs, context files and challenge files. Build the grader: sandbox, admission, error-recovery statuses, merged-environment checker, export and kernel replay, axiom collection, Comparator strict check, size and Mathlib checks, records. Pass the six acceptance tests in section 5.1. Report pack sizes, build time and hardware, and extrapolate the Phase B build cost.
- **Gate 1, pilot.** Two models, one Anthropic and one OpenAI (proposal: Claude Opus 5.5 and GPT-6.2 Astra), Phase A items, one sample, with the names-only control: 12 informalizations, 24 reformalizations and 12 control calls, 48 calls and 36 compile jobs in all. Calibrate the copied-run limit and the time limits. Record both automated scores for every target and anchor. Report tokens and cost per call so the full matrix can be priced. Build the synthetic generator and publish the three module hashes.
- **Gate 2, Phase A.** Full matrix, control and synthetic modules on six items. This is publishable alone.
- **Gate 3, Phase B.** The owner sets a budget cap from the Gate 0 build figures and the Gate 1 cost per call. Then M08, then M01, then M04 and M05, as the cap allows.
- **Gate 4.** Report and site integration.

**Decisions recorded**

1. All ten modules stay, M05 included as the stress item.
2. Names travel through the account in v1. The renamed arm waits for v2.
3. Seven models: the six from v0.1 plus GPT-6.2 Sol. Kimi is not in v1.
4. The budget cap waits for the Gate 0 build figures and the Gate 1 cost per call.
5. Accounts enter the ledger only after the owner has looked. The first batch sets the standard.
6. The headline is Statement PASS. Full PASS is reported separately.
7. Comparator: the `v4.33.0` tag with the port of `41a0907` and `2312244`, replaced by an unmodified upstream release once one with both fixes works with the archive's Lean.
8. Context packs: each used declaration with three unused declarations of the same file. Whole owning files made M02's pack 168,366 tokens and M10's 134,618; with three decoys they are 81,772 and 35,796, so every model in the lineup can take every Phase A item.

**Future Phase B verification**

- Wall-clock cost and hardware for a full build of Phase B (`M01`, `M04`, `M05`, `M08`) and the remaining archive beyond the `1,116`-module Phase A closure (see the Gate 0 extrapolation in `results/gate-0/REPORT.md`).

---

## Sources

- Rosetta spine and inventory: https://github.com/dial481/riemann-hypothesis-rosetta/blob/main/results/SPINE.md
- Proof archive at the pin: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
- Proof explainer, version 1 (164 pages, 21 November 2026) and version 2: https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/ and source at https://github.com/mrubinst/alpoge-claude-rh-explained
- Comparator: https://github.com/leanprover/comparator
- ITPEval: https://arxiv.org/pdf/2607.19407
- Round-trip verification: https://arxiv.org/abs/2604.25031
- BEq: https://proceedings.iclr.cc/paper_files/paper/2025/hash/d630537fc4402cfa3ebbc7450a0cac91-Abstract-Conference.html
- BEq+: https://arxiv.org/abs/2406.07222
