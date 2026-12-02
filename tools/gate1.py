"""Run Gate 1 / Gate 2 model calls after spend approval. See docs/design.md.

Each accepted stream without final usage keeps its own worst-case reservation.
Transient failures are retried within the run cap. Completed requests are reused
only at the same settings, conversation and template hashes.
"""
import argparse
from collections import Counter
from decimal import Decimal, InvalidOperation
import json
import os
from pathlib import Path
import re
import shlex
import sys

from gate1_client import Client, MILLION, OUTPUT_CAP, count, money, output_cap
from prompt_templates import load_templates, template_hashes
import metrics

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ACCOUNT_GATE_LIMIT = 12


def fill(template, values):
    """The template with each {FIELD} replaced in one pass, so that text put
    in (a module, an account) is never itself substituted."""
    missing = sorted(set(re.findall(r"\{([A-Z_]+)\}", template)) - set(values))
    if missing:
        raise SystemExit("unfilled fields: %s" % missing)
    return re.sub(r"\{([A-Z_]+)\}", lambda m: values[m.group(1)], template)


def safe(name):
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", name)


def tokens(text):
    import tiktoken
    return len(tiktoken.get_encoding("o200k_base").encode(text))


def input_dir_for(item, synthetic_dir):
    primary = os.path.join(ROOT, "results", "gate-0", "inputs", item)
    if os.path.isdir(primary):
        return primary
    if synthetic_dir:
        alt = os.path.join(os.path.abspath(synthetic_dir), "inputs", item)
        if os.path.isdir(alt):
            return alt
    raise SystemExit("inputs not found for item %s" % item)


def sample_suffix(sample_idx, total_samples):
    return "" if total_samples == 1 else (".s%d" % sample_idx)


def worst_call_usd(cfg):
    input_rate = max(money(cfg["input_usd_per_million"]), money(cfg.get("cached_input_usd_per_million", 0)))
    return (count(cfg["max_input_tokens"]) * input_rate + output_cap(cfg) * money(cfg["output_usd_per_million"])) / MILLION


def load_reused_account(accounts_dirs, item, writer, sfx, source):
    for base in accounts_dirs:
        acc_dir = Path(base) / "accounts"
        if not acc_dir.is_dir():
            acc_dir = Path(base)
        stem = f"{item}.{safe(writer)}{sfx}"
        gate_path = acc_dir / f"{stem}.gate.json"
        if not gate_path.is_file():
            continue
        gates = json.loads(gate_path.read_text(encoding="utf-8"))
        cand_path = None
        if (gates.get("first") or {}).get("admissible") is True:
            cand_path = acc_dir / f"{stem}.md"
        elif (gates.get("repair") or {}).get("admissible") is True:
            cand_path = acc_dir / f"{stem}.repair.md"
        if cand_path and cand_path.is_file():
            text = cand_path.read_text(encoding="utf-8")
            check = metrics.account_gate(text, source, ACCOUNT_GATE_LIMIT)
            if not check["admissible"]:
                raise ValueError(f"reused account {cand_path.name} failed local account gate: {check['reason']}")
            return text, gates
    return None, None


def read_credentials(path, names):
    """Read selected assignment values as data, without running shell code."""
    credentials = {}
    with Path(path).expanduser().open(encoding="utf-8") as stream:
        for line in stream:
            match = re.match(r"^\s*(?:export\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*=(.*)$", line)
            if match and match[1] in names:
                try:
                    values = shlex.split(match[2], comments=True)
                except ValueError:
                    raise ValueError("invalid quoting for a selected credential") from None
                if len(values) != 1 or not values[0]:
                    raise ValueError("expected a single nonempty credential value")
                credentials[match[1]] = values[0]
    return credentials


def dry_run_summary(args, models, common, inf_t, ref_t, pairs, writers, readers, proxies):
    calls, repairs, input_tokens = Counter(), Counter(), Counter()
    for item in args.items:
        source_item = proxies.get(item, item)
        inp = input_dir_for(source_item, None if item in proxies else args.synthetic_dir)
        read = lambda n: Path(inp, n).read_text(encoding="utf-8")
        source, decls, context = read("source.txt"), read("declarations.txt"), read("context.txt")
        inf_tokens = tokens(fill(inf_t, dict(common, DECLARATIONS=decls, CONTEXT=context, SOURCE=source)))
        ref_fields = dict(common, ITEM_ID=item, CONTEXT=context)
        base_trial_tokens = tokens(fill(ref_t, dict(ref_fields, ACCOUNT=""))) + 4000
        control_tokens = tokens(fill(ref_t, dict(ref_fields, ACCOUNT=decls)))
        if item in proxies:
            print(f"dry-run: {item} input estimate uses public {source_item}")
        for s_idx in range(1, args.samples + 1):
            sfx = sample_suffix(s_idx, args.samples)
            reused = {}
            for model in writers:
                acc, _ = (None, None) if item in proxies else load_reused_account(args.accounts_from, item, model, sfx, source)
                if acc is not None:
                    reused[model] = acc
                else:
                    calls[model] += 1
                    repairs[model] += 1
                    input_tokens[model] += inf_tokens
            for writer, model in pairs:
                calls[model] += 1
                if writer in reused:
                    input_tokens[model] += tokens(fill(ref_t, dict(ref_fields, ACCOUNT=reused[writer])))
                else:
                    input_tokens[model] += base_trial_tokens
            for model in readers:
                calls[model] += 1
                input_tokens[model] += control_tokens
    print(f"dry-run: nominal_calls={sum(calls.values())} optional_repairs={sum(repairs.values())} "
          f"output_tokens_per_call={args.dry_run_output_tokens}")
    total_input_cost = Decimal(0)
    max_reservation = Decimal(0)
    caps = dict(args.provider_cap)
    for model, n in calls.items():
        cfg = models[model]
        input_cost = input_tokens[model] * money(cfg["input_usd_per_million"]) / MILLION
        total_input_cost += input_cost
        est_out = min(args.dry_run_output_tokens, output_cap(cfg))
        estimate = input_cost + n * est_out * money(cfg["output_usd_per_million"]) / MILLION
        reservation = worst_call_usd(cfg)
        max_reservation = max(max_reservation, reservation)
        effective_cap = min(money(args.cap), money(caps.get(cfg["api"], args.cap)))
        print(f"{model} calls={n} optional_repairs={repairs[model]} estimated_input_tokens={input_tokens[model]} "
              f"estimated_usd={estimate:.5f} single_reservation_usd={reservation} "
              f"fits_empty_ledger={reservation <= effective_cap}")
    print(f"dry-run: estimated_prompt_input_usd={total_input_cost:.4f}, "
          f"max_single_call_reservation_usd={max_reservation}, cap_usd={money(args.cap)}")
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--items", nargs="+", required=True)
    ap.add_argument("--models", nargs="+", required=True)
    ap.add_argument("--pair", nargs=2, action="append", metavar=("WRITER", "READER"),
                    help="select a directed pair; repeat to share accounts and controls")
    ap.add_argument("--provider-cap", nargs=2, action="append", default=[], metavar=("API", "USD"))
    ap.add_argument("--credentials-file", help="optional file of literal KEY=value assignments for live calls")
    ap.add_argument("--dry-run-proxy", nargs=2, action="append", default=[], metavar=("ITEM", "PUBLIC_ITEM"))
    ap.add_argument("--dry-run-output-tokens", type=int, default=32000,
                    help="assumed billable output tokens per nominal call, including reasoning")
    ap.add_argument("--model-config", required=True, help="JSON mapping model IDs to API and billing settings")
    ap.add_argument("--cap", required=True, help="US dollars for the whole run")
    ap.add_argument("--max-attempts", type=int, default=5, help="HTTP attempts per call, including the first")
    ap.add_argument("--base-delay", type=float, default=1.0, help="initial retry jitter ceiling in seconds")
    ap.add_argument("--max-delay", type=float, default=60.0, help="maximum retry delay in seconds, including Retry-After")
    ap.add_argument("--out", required=True)
    ap.add_argument("--samples", type=int, default=1, help="samples per (informalizer, item) pair (1 for Gate 1, 3 for Gate 2)")
    ap.add_argument("--accounts-from", action="append", default=[], metavar="DIR",
                    help="reuse verified admissible informalization accounts from DIR when present")
    ap.add_argument("--synthetic-dir", help="synthetic bundle directory produced by tools/synthetic.py")
    ap.add_argument("--dry-run", action="store_true", help="print offline call and token estimate without network calls")
    args = ap.parse_args()
    if args.samples < 1:
        ap.error("--samples must be >= 1")
    models = json.loads(Path(args.model_config).read_text())
    missing_models = [m for m in args.models if m not in models]
    if missing_models:
        ap.error("models missing from --model-config: %s" % ", ".join(missing_models))
    if len(set(map(safe, args.models))) != len(args.models):
        ap.error("model IDs must have distinct file names")

    pairs = [tuple(pair) for pair in args.pair] if args.pair else [(a, b) for a in args.models for b in args.models]
    if len(set(pairs)) != len(pairs) or any(m not in args.models for pair in pairs for m in pair):
        ap.error("pairs must be unique and refer to selected models")
    writers = list(dict.fromkeys(a for a, _ in pairs))
    readers = list(dict.fromkeys(b for _, b in pairs))
    proxies = dict(args.dry_run_proxy)
    if proxies and (not args.dry_run or any(i not in args.items for i in proxies)):
        ap.error("input proxies apply only to selected dry-run items")
    if not 0 <= args.dry_run_output_tokens <= OUTPUT_CAP:
        ap.error("dry-run output token estimate outside the supported range")
    caps = dict(args.provider_cap)
    if len(caps) != len(args.provider_cap) or set(caps) - {"openai", "anthropic", "gemini", "openrouter", "openai-compatible"}:
        ap.error("provider caps must name distinct supported APIs")
    templates = load_templates()
    pins = json.loads(Path(ROOT, "config", "pins.json").read_text(encoding="utf-8"))
    common = {"LEAN_VERSION": pins["lean"], "MATHLIB_REV": pins["mathlib"][:12]}
    inf_t, ref_t, rep_t = templates["informalize"], templates["reformalize"], templates["account_repair"]

    calls = os.path.join(args.out, "calls")
    try:
        credentials = {}
        if args.credentials_file and not args.dry_run:
            names = {models[m]["key_env"] for m in writers + readers}
            credentials = read_credentials(args.credentials_file, names)
        client = Client(models, args.cap, calls, template_hashes(templates), max_attempts=args.max_attempts,
                        base_delay=args.base_delay, max_delay=args.max_delay, provider_caps=caps, credentials=credentials)
    except (ValueError, InvalidOperation) as exc:
        ap.error(str(exc))
    if args.dry_run:
        return dry_run_summary(args, models, common, inf_t, ref_t, pairs, writers, readers, proxies)

    for d in ("calls", "accounts", "candidates"):
        os.makedirs(os.path.join(args.out, d), exist_ok=True)

    for item in args.items:
        inp = input_dir_for(item, args.synthetic_dir)
        read = lambda n: Path(inp, n).read_text(encoding="utf-8")
        source, decls, context = read("source.txt"), read("declarations.txt"), read("context.txt")
        cdir = os.path.join(args.out, "candidates", item)
        os.makedirs(cdir, exist_ok=True)
        for s_idx in range(1, args.samples + 1):
            sfx = sample_suffix(s_idx, args.samples)
            accounts = {}
            for a in writers:
                reused_acc, reused_gates = load_reused_account(args.accounts_from, item, a, sfx, source)
                if reused_acc is not None:
                    print(item, "informalize (reused)", a, sfx or "s1")
                    out_md = Path(args.out, "accounts", "%s.%s%s.md" % (item, safe(a), sfx))
                    out_gate = Path(args.out, "accounts", "%s.%s%s.gate.json" % (item, safe(a), sfx))
                    if not out_md.exists():
                        out_md.write_text(reused_acc, encoding="utf-8")
                    if not out_gate.exists():
                        out_gate.write_text(json.dumps(dict(reused_gates, reused=True), indent=2), encoding="utf-8")
                    accounts[a] = reused_acc
                    continue
                print(item, "informalize", a, sfx or "s1")
                prompt = fill(inf_t, dict(common, DECLARATIONS=decls, CONTEXT=context, SOURCE=source))
                r = client.call(a, prompt, os.path.join(calls, "%s.informalize.%s%s.json" % (item, safe(a), sfx)))
                gate = metrics.account_gate(r["content"], source, ACCOUNT_GATE_LIMIT)
                with open(os.path.join(args.out, "accounts", "%s.%s%s.md" % (item, safe(a), sfx)),
                          "w", encoding="utf-8") as f:
                    f.write(r["content"])
                print("  account gate:", gate)
                gates = {"first": gate}
                account = r["content"] if gate["admissible"] else None
                if account is None:
                    if gate["reason"] == "account is empty" and (r.get("finish_reason") or "").lower() in ("max_tokens", "length"):
                        print("  account repair skipped: empty output at token limit (%s)" % r.get("finish_reason"))
                        gates["repair_skipped"] = "max_tokens_empty"
                    else:
                        print(item, "informalize repair", a, sfx or "s1")
                        conv = [{"role": "user", "content": prompt}, {"role": "assistant", "content": r["content"]},
                                {"role": "user", "content": fill(rep_t, {"REASON": gate["reason"]})}]
                        r2 = client.call(a, conv,
                                         os.path.join(calls, "%s.informalize-repair.%s%s.json" % (item, safe(a), sfx)))
                        gate2 = metrics.account_gate(r2["content"], source, ACCOUNT_GATE_LIMIT)
                        with open(os.path.join(args.out, "accounts", "%s.%s%s.repair.md" % (item, safe(a), sfx)),
                                  "w", encoding="utf-8") as f:
                            f.write(r2["content"])
                        print("  account gate after repair:", gate2)
                        gates["repair"] = gate2
                        if gate2["admissible"]:
                            account = r2["content"]
                with open(os.path.join(args.out, "accounts", "%s.%s%s.gate.json" % (item, safe(a), sfx)),
                          "w", encoding="utf-8") as f:
                    json.dump(gates, f, indent=2)
                if account is not None:
                    accounts[a] = account
            for b in readers:
                for a, account in accounts.items():
                    if (a, b) not in pairs:
                        continue
                    print(item, "reformalize", a, "->", b, sfx or "s1")
                    r = client.call(b, fill(ref_t, dict(common, ITEM_ID=item, CONTEXT=context, ACCOUNT=account)),
                                    os.path.join(calls, "%s.reformalize.%s.%s%s.json" % (item, safe(a), safe(b), sfx)))
                    with open(os.path.join(cdir, "trial.%s.%s%s.txt" % (safe(a), safe(b), sfx)),
                              "w", encoding="utf-8") as f:
                        f.write(r["content"])
                print(item, "control", b, sfx or "s1")
                r = client.call(b, fill(ref_t, dict(common, ITEM_ID=item, CONTEXT=context, ACCOUNT=decls)),
                                os.path.join(calls, "%s.control.%s%s.json" % (item, safe(b), sfx)))
                with open(os.path.join(cdir, "control.%s%s.txt" % (safe(b), sfx)),
                          "w", encoding="utf-8") as f:
                    f.write(r["content"])
    spent, outstanding = client.totals()
    print(f"spent: {spent} USD, outstanding reservations: {outstanding} USD")
    return 0


if __name__ == "__main__":
    sys.exit(main())
