# Gate 1, Stage A: one item, one cheap model

Stage A checks the pipeline end to end on one item before money is spent on more. It ran `tools/gate1.py` on item M06 with one model, `deepseek/deepseek-v4.1-flash-1017`, through OpenRouter. The calls were pinned to the providers `deepseek` and `deepinfra/fp8` with no fallback, at the highest reasoning setting and the 128,000-token output cap. All three calls were served by DeepInfra. They cost 0.0196 US dollars in all.

- **informalize**: the model wrote an English account of the module (`accounts/`). The account passed the account gate.
- **reformalize (trial)**: the model rebuilt the module from that account.
- **control**: the model rebuilt the module from the names-only account, which lists the declaration names and kinds, with no descriptions.

The prompts were filled from `docs/design.md`, section 2, and the packs in `results/gate-0/inputs/M06`. Each call file records the SHA-256 of its prompt (design v0.3.3). Design v0.3.4 changed the prompts after Stage B.

## Results

Both rebuilds were graded by `tools/grade.py`, grader version `239bda5c24a6688e` (`graded/`). They were first graded by `e11fcf0f35af6ed8`, then by `b5e0622e7083417b`, `765deeee4776a968`, `441630c5e449ef0d`, `dbc9d4890289ff42`, `1a7b3b41f44856a9` and `e6641497278702b3`; the fixes after the outside reviews (designs v0.3.5 to v0.3.11) changed no outcome here. Each target's outcome is correct, wrong or not decided (`docs/equivalence.md`).

| Target | Trial | Control |
|---|---|---|
| `Tm` | identical | mismatch |
| `qminor` | proven equal | blocked |
| `qdet` (anchor) | same after unfolding | blocked |
| `RTT` | identical | mismatch |
| `QSkewRow` | same after unfolding | mismatch |
| `QSkewCol` | same after unfolding | mismatch |
| `QDetCentral` | identical | mismatch |
| `QDetHW` | identical | mismatch |
| `QComatrix` | mismatch | mismatch |
| **Correct / wrong / not decided** | **8 / 0 / 1** | **0 / 0 / 9** |

The trial's anchor passes. The control fails at the anchor (E5).

- `qminor` uses `(List.finRange t).map f` where the original uses `List.ofFn f`. Lean proved the two values equal by `congr!` and `exact?`, which found `List.ofFn_eq_map`. The eighth strategy supplies the proof in `equiv/trial/Proof40b62973c276fb7c-0.lean`. The adjacent output file records the axiom check.
- `QSkewRow` writes `fun k => a (τ k)` for `a ∘ τ`, and `QSkewCol` writes `fun k => b (τ k)` for `b ∘ τ`: the same statements written another way.
- `QComatrix` places an integer cast differently inside a definition whose value is a proposition. Such values are compared as written only, so it is not decided. It is not counted as wrong.

To grade the rebuilds again:

    python3 tools/grade.py --item M06 --candidates results/gate-1/stage-a/candidates/M06 --out OUT \
        --archive ARCHIVE --toolchain TOOLCHAIN --tools TOOLS --landrun LANDRUN --work WORK
