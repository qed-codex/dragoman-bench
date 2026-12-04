# Gate 2 calibration and low-cost model shootout

Two runs calibrate cross-family round-trip scoring, synthetic trap detection, and cost-versus-coverage trade-offs across six models (`claude-opus-5-5`, `gpt-6.2-astra`, `gemini-4-carbon`, `mistral-large-4`, `mistral-small-2603`, and `deepseek/deepseek-v4.1-flash-1017`). Machine-readable aggregates are in `summary.json`.

## Runs

1. **`option-a/` (`25` calls, `$23.27490` USD):**
   - **Sealed synthetic traps (`S01`, `S02`, `S03`; `47` public targets, `15` planted traps):** Names-only controls passed `0 / 47` (`0.0%`) targets and `0 / 15` traps; cross-family round trips (`claude-opus-5-5 -> gemini-4-carbon`, `gemini-4-carbon -> deepseek/deepseek-v4.1-flash-1017`, `deepseek/deepseek-v4.1-flash-1017 -> claude-opus-5-5`) passed **`47 / 47` (`100.0%`)** statement and full coverage with **`15 / 15` traps preserved**. Raw synthetic call, account, and candidate files remain sealed outside the repository so the trap modules are not exposed.
   - **Real archive slices (`M02`, `M03`, `M07`):**
     - `M02` (`27` targets): controls `3.7%` / `0.0%`; `claude-opus-5-5 -> gpt-6.2-astra` `37.0%` statement / `40.7%` kernel / `37.0%` full (`0` wrong); `gpt-6.2-astra -> claude-opus-5-5` `33.3%` statement / `96.3%` kernel / `33.3%` full (`0` wrong).
     - `M03` (`113` targets): controls `0.0%` / `0.9%` statement; `claude-opus-5-5 -> gpt-6.2-astra` `23.0%` statement / `59.3%` kernel / `23.0%` full; `gpt-6.2-astra -> claude-opus-5-5` `69.9%` statement / `99.1%` kernel / `69.9%` full (`79 / 113` correct, `0` wrong).
     - `M07` (`18` targets): frontier control (`claude-opus-5-5`) reached `27.8%` statement (`5 / 18`, `13` undecided, `0` wrong) / `22.2%` full (`header_mismatch: true`); `claude-opus-5-5` self-trial exhausted its `128,000`-token output budget on internal reasoning (`E1`), motivating single-shot empty-truncation scoring without paid retry turns.

2. **`shootout-lowcost/` (`48` calls, `$3.89350` USD; `$1.58113` across all `45` Mistral and DeepSeek calls, reusing `option-a` frontier accounts via `--accounts-from`):**
   - Graded with `rtelab` (`includeInit := false`, `header_mismatch: false` on all admitted candidates) and unified `rtcheck` proof-cache keys.
   - **`deepseek/deepseek-v4.1-flash-1017` (`$0.013` / call average):**
     - `M02`: `40.7%` statement (`11 / 27`) and `33.3%` full (`9 / 27`) decoding `gpt-6.2-astra`; `37.0%` statement and `29.6%` full decoding `claude-opus-5-5`; `0.0%` control.
     - `M03`: `37.2%` statement (`42 / 113`), `41.6%` kernel (`47 / 113`), and `30.1%` full (`34 / 113`) decoding `gpt-6.2-astra`; `13.3%` statement and `23.9%` kernel on self-round-trip; `0.0%` control.
     - `M07`: `88.9%` statement (`16 / 18` correct, `2` undecided, `0` wrong) and `33.3%` full decoding `claude-opus-5-5`; `55.6%` statement (`10 / 18`, `clean_compile: true`) and `22.2%` full on self-round-trip; `0.0%` control.
   - **`mistral-large-4` (`$0.085` / call average):** `37.0%` statement / `29.6%` full on `M02`, `18.6%` statement / `16.8%` full on `M03` (decoding `gpt-6.2-astra`), and `66.7%` statement / `22.2%` full on `M07` (decoding `claude-opus-5-5`).
   - **`mistral-small-2603` (`$0.012` / call average):** `0.0%` (`E2` / `E4`) across all reformalizer trials on `M02`, `M03`, and `M07`.
   - **`gemini-4-carbon` (`HIGH` thinking, `32,768` output token limit):** Exhausted `32,765` thinking tokens with empty text on `90k`-token `M02` prompts (`E1`).

## Repeatable candidate-model evaluation (`< $1`)

To evaluate a new model `NEW_MODEL` in `config/models.json` against the frozen `M02`, `M03`, and `M07` reference accounts without re-running frontier informalizers:

```bash
python3 tools/gate1.py \
  --items M02 M03 \
  --accounts-from results/gate-2/option-a \
  --models gpt-6.2-astra claude-opus-5-5 NEW_MODEL \
  --pair gpt-6.2-astra NEW_MODEL \
  --pair claude-opus-5-5 NEW_MODEL \
  --pair NEW_MODEL NEW_MODEL \
  --model-config config/models.json \
  --provider-cap openai 0 \
  --provider-cap anthropic 0 \
  --cap 2.00 \
  --out results/candidates-eval/NEW_MODEL
```
