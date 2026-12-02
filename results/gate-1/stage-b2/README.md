# Gate 1, Stage B, second run: the prompts of design v0.3.4

This run repeats Stage B with the prompts of design v0.3.4: the reformalize prompt says that none of the declarations the account describes are in the context import, the informalize prompt asks the account to say when a type must lie in `Type`, and a refused account gets one repair turn. The model, providers and settings are those of the first run (`../stage-b/`). The six items ran in parallel.

All 20 calls were served by DeepInfra and ended normally. By their usage records they cost 0.1941 US dollars. The key's spend rose by 0.2312 US dollars; the difference, 0.0371, is calls cut off by dropped connections and retried, which left no record. Over both runs, Stage B cost 0.3952 US dollars of its cap of 3.

## The account gate

All six accounts were admitted. Those of M02 and M10 were refused at first, for copying runs of 22 and 17 Lean tokens (the limit is 12), and passed after the repair turn. Both versions and both gate results are in `accounts/`.

## Results

Graded by `tools/grade.py`, grader version `239bda5c24a6688e` (`graded/`). Counts are targets correct / wrong / not decided (`docs/equivalence.md`).

The rebuilds were first graded by `e11fcf0f35af6ed8`, which gave the trials 37 / 15 / 148 and the controls 2 / 12 / 186. The fixes after the outside review (design v0.3.5) changed four rows:
- M02's `SDLat.smulLat` is now not decided, not correct. Its value holds a proposition, so it is compared as written, and the rebuild has `Matrix.mulVecLin` where the original has `DFunLike.coe`.
- M10's `GoodCusp`, and `haarVol` in M09's control, are now wrong, not decided. Each is a definition whose body did not elaborate, so its whole value is `sorry`, and its type differs from the original's. A whole-value `sorry` now counts as not delivered, whatever the type.
- M09's control lacks the instance `isMulRightInvariant_of_haar`, which the module names. That is now wrong, not decided: an instance the module names is matched by its name only.

Grader `b5e0622e7083417b` gave those counts; `765deeee4776a968` (design v0.3.6) changed none. One row of M09's control, `isHaarMeasure_haarVol_KO`, is still not decided, now as blocked rather than as differing: it needs `haarVol`, which is wrong, through a helper of the rebuild's own, and such a declaration is now blocked as when it names the failed declaration directly. Graders `441630c5e449ef0d` (design v0.3.7), `dbc9d4890289ff42` (design v0.3.8), `1a7b3b41f44856a9` (design v0.3.9), `e6641497278702b3` (design v0.3.10) and `1feffea0b1c765e4` (design v0.3.11) changed no row.

| Item | Targets | Trial | Trial anchor | Control | Control anchor |
|---|---:|---|---|---|---|
| M02 | 27 | 5 / 11 / 11 | fails (E6) | 0 / 0 / 27 | fails (E6) |
| M03 | 113 | 0 / 0 / 113 | fails (E6) | 0 / 0 / 113 | fails (E6) |
| M06 | 9 | 2 / 0 / 7 | fails (E5) | 0 / 0 / 9 | fails (E6) |
| M07 | 18 | 13 / 1 / 4 | passes; proofs incomplete (E7) | 0 / 0 / 18 | fails (E6) |
| M09 | 22 | 15 / 0 / 7 | passes; proofs incomplete (E7) | 2 / 6 / 14 | passes; proofs incomplete (E7) |
| M10 | 11 | 1 / 4 / 6 | fails (E5) | 0 / 8 / 3 | fails (E4) |
| **All** | **200** | **36 / 16 / 148** | **2 of 6** | **2 / 14 / 184** | **1 of 6** |

In the first run, the four items rebuilt gave 14 / 123 / 14 of 151 targets, with 2 of 4 anchors passing.

## What the results show

- **M03.** The rebuild now writes all 113 declarations, and none is correct. 55 are not decided because their universe parameters differ from the original's. 57 are definitions whose values are not definitionally equal: 56 are of a kind compared as written only, and for one no strategy proved the values equal. One is blocked. The account says "All displayed types are small types in `Type`", and the rebuild still writes `Type*` 115 times.
- **M09** was rebuilt for the first time: 15 of 22 targets are correct and the anchor's statement passes.
- **M06's** anchor fails this time. The rebuild's `qminor` is not definitionally equal to the original, no strategy proved the two equal, and the six declarations built on it are blocked. Stage A and the first run of Stage B, both with the prompts of v0.3.3, passed this anchor; with the prompts changed, this run does not show whether the difference comes from the prompts or from run-to-run variation.
- **M10's** `TypeLaw` is not decided. Its value is definitionally equal to the original's, but the rebuild supplies an instance of its own where the original uses one from the archive, and the two are not equal when only instances are unfolded, so the checker counts the values as written differently.
- **M02.** Nine statements do not elaborate, so Lean put `sorry` in them, and two more, `D7` and `D7.colsS`, are in the file but do not elaborate at all, so the grader counts them as missing.
