# Gate 1, Stage B: six items, one low-cost model

Stage B ran `tools/gate1.py` on the six Phase A items with the settings of Stage A: `deepseek/deepseek-v4.1-flash-1017` through OpenRouter, providers `deepseek` and `deepinfra/fp8` with no fallback, the highest reasoning setting and the 128,000-token output cap, under a cap of 3 US dollars. The prompts are those of design v0.3.3; v0.3.4 changed them after this stage, and gave a refused account one repair turn, which Stage B did not have. All 16 recorded calls were served by DeepInfra and ended normally. By their usage records they cost 0.1548 US dollars. The key's spend rose by 0.1640 US dollars over the stage; the difference, 0.0092, is the M09 control call cut off by the dropped connection, which left no record.

The run stopped once on a dropped connection, which `tools/gate1.py` did not retry. It now retries on any connection error, and the remaining four items ran in parallel.

## The account gate

The English accounts of M03, M06, M07 and M10 passed the gate. Those of M02 and M09 were refused: they copy runs of 31 and 18 Lean tokens from the source, and the limit is 12. A refused account gets no rebuild, so M02 and M09 have the control only.

## Results

Graded by `tools/grade.py`, grader version `239bda5c24a6688e` (`graded/`). Counts are targets correct / wrong / not decided (`docs/equivalence.md`).

The rebuilds were first graded by `e11fcf0f35af6ed8`. The fixes after the outside review (design v0.3.5) changed one row: M09's control lacks the instance `isMulRightInvariant_of_haar`, which the module names, and an instance the module names is now matched by its name only, so its absence is wrong rather than not decided. Graders `b5e0622e7083417b`, `765deeee4776a968` (design v0.3.6), `441630c5e449ef0d` (design v0.3.7), `dbc9d4890289ff42` (design v0.3.8), `1a7b3b41f44856a9` (design v0.3.9), `e6641497278702b3` (design v0.3.10) and `1feffea0b1c765e4` (design v0.3.11) gave the same results; the fixes of the last six changed no row here.

| Item | Targets | Trial | Trial anchor | Control | Control anchor |
|---|---:|---|---|---|---|
| M02 | 27 | account refused | | 0 / 0 / 27 | fails (E6) |
| M03 | 113 | 0 / 113 / 0 | fails (E4) | 0 / 0 / 113 | fails (E6) |
| M06 | 9 | 3 / 0 / 6 | passes, full pass | 0 / 0 / 9 | fails (E6) |
| M07 | 18 | 11 / 1 / 6 | passes; proofs incomplete (E7) | 0 / 0 / 18 | fails (E6) |
| M09 | 22 | account refused | | 3 / 9 / 10 | passes; proofs incomplete (E7) |
| M10 | 11 | 0 / 9 / 2 | fails (E4) | 0 / 0 / 11 | fails (E5) |
| **All** | **200** | **14 / 123 / 14** of 151 | **2 of 4** | **3 / 9 / 188** | **1 of 6** |

## What the results show

- **M03.** The rebuild is the import line alone, so all 113 targets are missing. Its reasoning weighs two readings of the prompt's "It makes available every declaration in the reference material", settles on the one in which the declarations it was asked for were already there, and also judges writing all 113 by hand impossible. M03 has no reference material.
- **Universes.** Eight rows of the trials are not decided because their universe parameters differ from the original's: the rebuild wrote `Type*` where the original quantifies over `Type`, 6 in M06 and 2 in M10. The grader compares nothing further in such a row. `Type*` states the result for every universe, which is a different statement. The English accounts do not say which universe.
- **M10.** Six of the rebuilt statements do not elaborate, so Lean put `sorry` in them. Three more are in the file but do not elaborate at all, so the grader counts them as missing. Most of the errors come from `Type*` where the reference material expects `Type`.
- **M07.** The anchor's statement passes and its proof does not. One definition's body did not elaborate, so its value is `sorry`, which counts as wrong.
- **M09's control** rebuilt the anchor's statement from the declaration names and the reference material alone.
- **M06**, run again: the anchor passes with a full pass. `Tm` is proven equal to the original by `grind` (`equiv/M06/`).
