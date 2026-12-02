"""Offline regressions for the grader, prompts, streaming and spend ledger."""

from email.message import Message
from io import BytesIO
from ipaddress import IPv4Address, IPv4Network
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import patch

import gate1
import gate1_client as api
import grade
import lean_lex
import metrics
import prompt_templates
import report


class BenchmarkTests(unittest.TestCase):
    def test_header_and_body(self):
        code = '/- /- import Hidden -/ -/\nimport RoundTrip.Context.M06\n\ndef label := "import Fake"'
        self.assertEqual(lean_lex.header(code)[0]["imports"], ["RoundTrip.Context.M06"])
        self.assertIn('def label', lean_lex.body(code))
        self.assertNotIn("Hidden", lean_lex.scrub(code))
        self.assertNotIn("Fake", lean_lex.scrub(code, blank_strings=True))

    def test_metrics_and_admission(self):
        src = "def f (n : Nat) := n + 4"
        gate = metrics.account_gate("It returns `n + 4`.", src, 2)
        self.assertFalse(gate["admissible"])
        self.assertEqual(gate["longest_copied_run"], 3)
        self.assertTrue(metrics.account_gate("It adds four.", src, 2)["admissible"])
        for blank in ("", "  \n\t ", "\u200b\ufeff\u2800", "`   `"):
            empty_gate = metrics.account_gate(blank, src, 2)
            self.assertFalse(empty_gate["admissible"])
            self.assertEqual(empty_gate["reason"], "account is empty")
        code = "import RoundTrip.Context.M06\n" + src
        self.assertEqual(metrics.size_ratios(code, src)["token_ratio"], 1)
        self.assertTrue(grade.admit(code, "M06")[0])
        self.assertEqual(grade.admit(code + "\naxiom bad : False", "M06")[1], "E2")
        self.assertEqual(grade.admit(code, "M09")[1], "E2")

    def test_templates_match_v0311(self):
        texts = prompt_templates.load_templates()
        self.assertEqual(prompt_templates.template_hashes(texts), {
            "account_repair": "f2de408810c06dc3297043ac156a42b8bf5f976de53f15d31477e842a537ab2c",
            "informalize": "a11ca3f4928c0d6d29e9501b8e0df8c32c0cb75f22d528384cc8121caf1ec016",
            "reformalize": "45de9b6ea3c49becb2cd15279876ecf27ccdd5dbdc8de43889d3d67316e975f1"})
        for name, text in texts.items():
            self.assertTrue(text.endswith("\n"), name)
        self.assertNotIn("{SOURCE}", texts["reformalize"])
        self.assertEqual(gate1.fill("{ACCOUNT}", {"ACCOUNT": "{SOURCE}"}), "{SOURCE}")
        self.assertEqual(report.load_templates(), texts)

    def test_published_privacy(self):
        work = os.path.abspath("test-work")
        scratch = os.path.join(work, "check")
        self.assertEqual(grade.scrub_paths(f"{Path(scratch) / 'proof'} {Path(work) / 'log'}", work, scratch),
                         "<check>/proof <work>/log")
        root = Path(grade.ROOT)
        paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
        leak = re.compile(rb"/(?:work|home|Users|tmp)/")
        credit = re.compile(rb"(?:designed|written|developed|reviewed|generated) (?:with|by|using) "
                            rb"(?:an? )?(?:ai assist|chatgpt|claude|anthropic|openai|codex|gemini)")
        ipv4 = re.compile(rb"(?<![\d.])(?:[0-9]{1,3}\.){3}[0-9]{1,3}(?![\d.])")
        ipv4_suffix = re.compile(rb"\.[0-9]{1,3}\.[0-9]{1,3}\.[0-9]{1,3}")
        examples = IPv4Network("192.0.2.0/24")
        for name in paths.split(b"\0"):
            if name and (root / os.fsdecode(name)).is_file():
                contents = (root / os.fsdecode(name)).read_bytes()
                self.assertIsNone(leak.search(contents), os.fsdecode(name))
                self.assertIsNone(credit.search(contents.lower()), os.fsdecode(name))
                if not ipv4_suffix.search(contents):
                    continue
                for literal in ipv4.findall(contents):
                    addr = IPv4Address(literal.decode())
                    self.assertTrue(addr.is_loopback or addr in examples, os.fsdecode(name))

    @unittest.skipUnless(os.name == "posix", "host cgroup leases use flock")
    def test_sweep_respects_live_cgroup_lease(self):
        open_fd = os.open
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "lease")
            with patch.object(grade.os, "open", side_effect=lambda _, flags, mode: open_fd(path, flags, mode)), \
                    patch.object(grade.Cgroup, "_sweep_empty") as sweep:
                with grade.cgroup_lock(exclusive=False):
                    grade.Cgroup.sweep()
                    sweep.assert_not_called()
                grade.Cgroup.sweep()
                sweep.assert_called_once()


def events(*data):
    return BytesIO(b": ping\r\n\r\n" + b"".join(
        b"data: " + (e if isinstance(e, str) else json.dumps(e)).encode() + b"\r\n\r\n" for e in data))


class StreamTests(unittest.TestCase):
    def test_chat_streams(self):
        cfg = {"input_usd_per_million": 2, "cached_input_usd_per_million": 1, "output_usd_per_million": 8}
        for provider in ("openai-compatible", "openrouter"):
            usage = {"prompt_tokens": 10, "completion_tokens": 5, "prompt_tokens_details": {"cached_tokens": 2},
                     "cost": "0.00006"}
            result = api.decode_stream(provider, events(
                {"choices": [{"delta": {"reasoning": "r", "content": "ok"}, "finish_reason": "stop"}]},
                {"choices": [], "usage": usage}, "[DONE]"))
            self.assertEqual((result["content"], result["reasoning"]), ("ok", "r"))
            expected = "0.000060" if provider == "openrouter" else "0.000058"
            self.assertEqual(api.charge(provider, cfg, result["usage"]), api.money(expected))
        structured = api.decode_stream("openai-compatible", events(
            {"choices": [{"delta": {"content": [
                {"type": "thinking", "thinking": [{"type": "text", "text": "plan"}]},
                {"type": "text", "text": "answer"},
            ]}, "finish_reason": "stop"}]},
            {"choices": [], "usage": {"prompt_tokens": 2, "completion_tokens": 3}}, "[DONE]"))
        self.assertEqual((structured["content"], structured["reasoning"]), ("answer", "plan"))
        with self.assertRaises(ValueError):
            api.decode_stream("openai-compatible", events({"choices": []}))
        with self.assertRaises(ValueError):
            list(api.sse_events([b'data: {"partial": true}\n']))

    def test_openai_responses(self):
        cfg = {"input_usd_per_million": 1, "output_usd_per_million": 8}
        result = api.decode_stream("openai", events(
            {"type": "response.output_text.delta", "delta": "ok"},
            {"type": "response.reasoning_summary_text.delta", "delta": "r"},
            {"type": "response.completed", "response": {"id": "id", "model": "gpt-test", "status": "completed",
                                                        "usage": {"input_tokens": 4, "output_tokens": 3}}}))
        self.assertEqual((result["content"], result["reasoning"]), ("ok", "r"))
        self.assertEqual(api.charge("openai", cfg, result["usage"]), api.money(".000028"))

    def test_anthropic_and_gemini(self):
        cfg = {"input_usd_per_million": 1, "output_usd_per_million": 2}
        result = api.decode_stream("anthropic", events(
            {"type": "message_start", "message": {"id": "id", "usage": {"input_tokens": 3, "output_tokens": 1}}},
            {"type": "content_block_delta", "delta": {"text": "ok"}},
            {"type": "message_delta", "delta": {"stop_reason": "end_turn"}, "usage": {"output_tokens": 5}},
            {"type": "message_stop"}))
        self.assertEqual(api.charge("anthropic", cfg, result["usage"]), api.money(".000013"))
        result = api.decode_stream("gemini", events(
            {"candidates": [{"content": {"parts": [{"text": "r", "thought": True}, {"text": "ok"}]},
                             "finishReason": "STOP"}],
             "usageMetadata": {"promptTokenCount": 3, "candidatesTokenCount": 2, "thoughtsTokenCount": 3,
                               "totalTokenCount": 8}}))
        self.assertEqual((result["content"], result["reasoning"]), ("ok", "r"))
        self.assertEqual(api.charge("gemini", cfg, result["usage"]), api.money(".000013"))

    def test_anthropic_effort(self):
        def payload():
            return api.request_spec("claude-test", {"api": "anthropic"}, [], "dummy")[2]
        with patch.dict(os.environ):
            os.environ.pop("ANTHROPIC_EFFORT", None)
            self.assertEqual(payload()["thinking"], {"type": "adaptive"})
            self.assertEqual(payload()["output_config"], {"effort": "high"})
            os.environ["ANTHROPIC_EFFORT"] = "max"
            self.assertEqual(payload()["output_config"], {"effort": "max"})

    def test_credential_assignments_are_literal(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "credentials"
            path.write_text("IGNORED='malformed\nexport SELECTED='test $VALUE' # comment\n")
            self.assertEqual(gate1.read_credentials(path, {"SELECTED"}), {"SELECTED": "test $VALUE"})

    def test_native_routing(self):
        for model, vendor, domain in (("gpt-test", "openai", "api.openai.com"),
                                      ("claude-test", "anthropic", "api.anthropic.com"),
                                      ("gemini-test", "gemini", "generativelanguage.googleapis.com")):
            url, headers, body = api.request_spec(model, {"api": vendor}, [{"role": "user", "content": "q"}], "dummy")
            self.assertIn(domain, url)
            self.assertIn("text/event-stream", headers.values())
            with self.assertRaises(ValueError):
                api.request_spec(model, {"api": "openrouter"}, [], "dummy")

    def test_durable_reservation_and_concurrent_cap(self):
        cfg = {"api": "openai-compatible", "key_env": "TEST_GATE1_KEY", "endpoint": "http://localhost/chat",
               "input_usd_per_million": 1, "output_usd_per_million": 1, "max_input_tokens": 2000}
        with tempfile.TemporaryDirectory() as folder, patch.dict(os.environ, TEST_GATE1_KEY="dummy"), \
                patch.object(socket, "create_connection", side_effect=AssertionError("network")):
            root = Path(folder)
            client = api.Client({"model": cfg}, ".131", root, {"informalize": "hash"})
            received = threading.Event()
            finish = threading.Event()
            errors = []

            def serve(*args):
                reservation = json.loads((root / "first.json").read_text())
                self.assertEqual(reservation["state"], "in_flight")
                self.assertEqual(api.money(reservation["reserved_usd"]), api.money(".13"))
                received.set()
                self.assertTrue(finish.wait(1))
                return {"content": "ok", "usage": {"prompt_tokens": 100, "completion_tokens": 900}}

            def first_call():
                try:
                    client.call("model", "account", root / "first.json")
                except BaseException as exc:
                    errors.append(exc)
                    received.set()

            with patch.object(api, "stream_request", side_effect=serve) as transport, \
                    patch.object(os, "fsync", wraps=os.fsync) as sync:
                worker = threading.Thread(target=first_call)
                worker.start()
                try:
                    self.assertTrue(received.wait(1))
                    self.assertGreaterEqual(sync.call_count, 2 if os.name == "posix" else 1)
                    with self.assertRaisesRegex(ValueError, "cap"):
                        client.call("model", "other", root / "second.json")
                    with self.assertRaisesRegex(ValueError, "unresolved"):
                        client.call("model", "account", root / "first.json")
                finally:
                    finish.set()
                    worker.join()
                self.assertEqual(errors, [])
                self.assertEqual(client.totals(), (api.money(".001"), 0))
                self.assertEqual(client.call("model", "account", root / "first.json")["content"], "ok")
                transport.assert_called_once()

            with patch.object(api, "stream_request", side_effect=EOFError):
                with self.assertRaises(EOFError):
                    client.call("model", "more", root / "second.json")
                self.assertEqual(client.totals(), (api.money(".001"), api.money(".13")))
                with self.assertRaisesRegex(ValueError, "cap"):
                    client.call("model", "third", root / "third.json")
            for value in ("NaN", "Infinity", "-1"):
                with self.assertRaises(ValueError):
                    api.Client({}, value, root, {})


class FakeResponse(BytesIO):
    def __init__(self, status, body, *, retry_after=None, disconnect=None):
        super().__init__(body)
        self.status = status
        self.headers = Message()
        self.headers["Content-Type"] = "text/event-stream" if status == 200 else "application/json"
        if retry_after is not None:
            self.headers["Retry-After"] = retry_after
        self.disconnect = disconnect

    def getheader(self, name):
        return self.headers.get(name)

    def __iter__(self):
        yield from iter(self.readline, b"")
        if self.disconnect is not None:
            raise self.disconnect


class RetryTests(unittest.TestCase):
    worst = api.money(".13")
    actual = api.money(".001")

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "call.json"
        self.enterContext(patch.dict(os.environ, TEST_GATE1_KEY="dummy"))
        self.enterContext(patch.object(os, "fsync"))  # Durability is checked separately with real fsync.
        self.connect = self.enterContext(patch.object(api.http.client, "HTTPSConnection"))
        self.snapshots = []
        self.connect.return_value.request.side_effect = lambda *args: self.snapshots.append(self.record())
        self.sleeps = []
        self.windows = []
        self.cfg = {"api": "openai", "key_env": "TEST_GATE1_KEY", "max_input_tokens": 2000,
                    "input_usd_per_million": 1, "output_usd_per_million": 1}

    def record(self):
        return json.loads(self.path.read_text())

    def client(self, *responses, cap=".65", **kwargs):
        self.connect.return_value.getresponse.side_effect = responses

        def midpoint(low, high):
            self.windows.append((low, high))
            return (low + high) / 2

        return api.Client({"model": self.cfg}, cap, self.path.parent, {}, sleep=self.sleeps.append,
                          rng=midpoint, **kwargs)

    @staticmethod
    def success():
        frame = {"type": "response.completed", "response": {"id": "x", "model": "model", "status": "completed",
                                                            "usage": {"input_tokens": 100, "output_tokens": 900}}}
        return FakeResponse(200, events(frame).getvalue())

    def call(self, client):
        return client.call("model", "account", self.path)

    def test_pre_stream_retry_after_and_full_jitter(self):
        errors = [FakeResponse(429, b"", retry_after="3"), FakeResponse(503, b"", retry_after="bad"),
                  FakeResponse(529, b"", retry_after="Thu, 01 Jan 1970 00:17:30 GMT"),
                  FakeResponse(500, b"")]
        client = self.client(*errors, self.success(), cap=".13", max_delay=6)
        with patch.object(api.time, "time", return_value=1000):
            result = self.call(client)
        self.assertEqual(self.windows, [(0, 1), (0, 2), (0, 4), (0, 6)])
        self.assertEqual(self.sleeps, [3, 1, 6, 3])
        self.assertEqual([r["attempts"] for r in self.snapshots], [1, 2, 3, 4, 5])
        self.assertTrue(all(api.money(r["reserved_usd"]) == self.worst for r in self.snapshots))
        self.assertTrue(all(r.closed for r in errors))
        self.assertEqual((result["attempts"], result["interrupted_streams"], result["unreconciled_usd"]), (5, 0, "0"))
        self.assertEqual(client.totals(), (self.actual, 0))

    def test_http_rejections_release_and_scrub(self):
        cases = [(status, "invalid_request_error") for status in (400, 401, 403, 404, 422)]
        cases.append((402, "insufficient_quota"))
        cases.extend((429, code) for code in ("insufficient_quota", "billing_hard_limit_reached",
                                              "billing_not_active", "account_deactivated"))
        for status, code in cases:
            with self.subTest(status=status, code=code):
                body = json.dumps({"error": {"code": code, "message": "private"}}).encode()
                response = FakeResponse(status, body, retry_after="45")
                client = self.client(response)
                with self.assertRaisesRegex(ValueError, rf"HTTP {status} \({code}\) after 1 attempt") as cm:
                    self.call(client)
                self.assertNotIn("private", str(cm.exception))
                self.assertTrue(response.closed)
                row = self.record()
                self.assertEqual((row["state"], row["cost_usd"], row["attempts"]), ("failed_pre_stream", "0", 1))
                self.assertEqual(client.totals(), (0, 0))
                self.assertEqual(self.sleeps, [])
                self.path.unlink()
        self.assertEqual(self.connect.call_count, len(cases))

    def test_pre_stream_exhaustion_and_resume(self):
        response = FakeResponse(503, b'{"error":{"code":"secret-token","message":"secret"}}')
        client = self.client(ConnectionResetError("private"), TimeoutError(), response, max_attempts=3)
        with self.assertRaisesRegex(ValueError, r"HTTP 503 \(unspecified\) after 3 attempts") as cm:
            self.call(client)
        self.assertNotIn("secret", str(cm.exception))
        self.assertEqual(self.sleeps, [.5, 1])
        self.assertEqual(self.record()["attempts"], 3)
        self.assertEqual(client.totals(), (0, 0))
        result = self.call(self.client(self.success()))
        self.assertEqual(result["attempts"], 4)
        self.assertEqual(client.totals(), (self.actual, 0))

    def test_mid_stream_retries_keep_every_unpriced_stream(self):
        partial = events({"type": "response.output_text.delta", "delta": "discard"}).getvalue()
        client = self.client(FakeResponse(200, partial),
                             FakeResponse(200, b'data: {"type":'),
                             FakeResponse(200, partial, disconnect=api.http.client.IncompleteRead(b"")),
                             FakeResponse(429, b'{"error":{"code":"rate_limit_exceeded"}}'), self.success(), cap=".52")
        row = self.call(client)
        self.assertEqual(row["content"], "")
        self.assertEqual([api.money(r["reserved_usd"]) for r in self.snapshots],
                         [self.worst * n for n in (1, 2, 3, 4, 4)])
        self.assertEqual([r["interrupted_streams"] for r in self.snapshots], [0, 1, 2, 3, 3])
        self.assertEqual((row["attempts"], row["interrupted_streams"]), (5, 3))
        self.assertEqual(client.totals(), (self.actual, self.worst * 3))
        self.assertEqual(self.call(client), row)
        with self.assertRaisesRegex(ValueError, "cap"):
            client.call("model", "other", self.path.with_name("other.json"))
        self.assertEqual(self.connect.call_count, 5)

    def test_mid_stream_cap_stops_before_second_connection(self):
        client = self.client(FakeResponse(200, b"", disconnect=TimeoutError()), cap=".25999")
        with self.assertRaisesRegex(ValueError, "cap .*after 1 attempt"):
            self.call(client)
        row = self.record()
        self.assertEqual((row["state"], row["attempts"], row["interrupted_streams"]), ("failed_unpriced", 1, 1))
        self.assertEqual(client.totals(), (0, self.worst))
        self.assertEqual(self.sleeps, [])
        self.connect.assert_called_once()

    def test_provider_cap_applies_before_initial_request_and_retry(self):
        client = self.client(FakeResponse(200, b""), cap="10", provider_caps={"openai": ".13"})
        api.durable_write(self.path.with_name("other.json"), {"api": "gemini", "cost_usd": "1"})
        with self.assertRaisesRegex(ValueError, "openai cap"):
            self.call(client)
        self.assertEqual(client.totals("openai"), (0, self.worst))
        with self.assertRaisesRegex(ValueError, "openai cap"):
            client.call("model", "next", self.path.with_name("next.json"))
        self.connect.assert_called_once()

    def test_sse_errors(self):
        for error in ({"error": {"type": "overloaded_error"}},
                      {"type": "response.failed", "response": {"error": {"code": "server_error"}}},
                      {"type": "error", "code": "rate_limit_error"}, {"type": "error"}):
            with self.subTest(error=error):
                client = self.client(FakeResponse(200, events(error).getvalue()), self.success())
                self.assertEqual(self.call(client)["attempts"], 2)
                self.assertEqual(client.totals(), (self.actual, self.worst))
                self.path.unlink()
        for code in ("invalid_request_error", "authentication_error", "permission_error"):
            with self.subTest(code=code):
                response = FakeResponse(200, events({"type": "error", "code": code, "message": "private"}).getvalue())
                client = self.client(response)
                with self.assertRaisesRegex(ValueError, rf"SSE error \({code}\) after 1 attempt"):
                    self.call(client)
                self.assertEqual(client.totals(), (0, self.worst))
                self.path.unlink()
        self.assertEqual(self.sleeps, [.5] * 4)
        # Mistral capacity/numeric SSE errors retry, and failed_unpriced resumes while retaining prior worst-case charge.
        mistral_err = {"type": "error", "error": {"type": "service_tier_capacity_exceeded", "code": "3505"}}
        c1 = self.client(FakeResponse(200, events(mistral_err).getvalue()), max_attempts=1)
        with self.assertRaisesRegex(ValueError, r"SSE error \(3505\) after 1 attempt"):
            self.call(c1)
        self.assertEqual(self.record()["state"], "failed_unpriced")
        self.assertEqual(c1.totals(), (0, self.worst))
        c2 = self.client(self.success(), cap=".26")
        resumed = self.call(c2)
        self.assertEqual((resumed["attempts"], resumed["interrupted_streams"]), (2, 1))
        self.assertEqual(c2.totals(), (self.actual, self.worst))
        self.path.unlink()

    def test_last_pre_stream_rejection_keeps_earlier_interruption(self):
        client = self.client(FakeResponse(200, b""), FakeResponse(408, b""), max_attempts=2)
        with self.assertRaisesRegex(ValueError, "HTTP 408 .*after 2 attempts"):
            self.call(client)
        self.assertEqual(client.totals(), (0, self.worst))
        self.assertEqual(self.record()["interrupted_streams"], 1)

    def test_invalid_retry_configuration(self):
        for kwargs in ({"max_attempts": 0}, {"base_delay": -1}, {"max_delay": float("inf")}):
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                self.client(**kwargs)
        self.connect.assert_not_called()


class SyntheticTests(unittest.TestCase):
    @unittest.skipUnless(Path(__file__).with_name("synthetic.py").is_file(), "generator is private until release")
    def test_make_specs_deterministic_and_trap_complete(self):
        import synthetic
        s1 = synthetic.make_specs("unit-seed-alpha")
        s2 = synthetic.make_specs("unit-seed-alpha")
        s3 = synthetic.make_specs("unit-seed-beta")
        self.assertEqual([x["source"] for x in s1], [x["source"] for x in s2])
        self.assertNotEqual([x["source"] for x in s1], [x["source"] for x in s3])
        self.assertEqual([(x["id"], x["matched_item"], x["expected_public"]) for x in s1],
                         [("S01", "M06", 9), ("S02", "M10", 11), ("S03", "M02", 27)])
        for sp in s1:
            self.assertEqual(set(sp["traps"]), set(synthetic.TRAP_KEYS))
            self.assertEqual(set(sp["mutants"]), set(synthetic.TRAP_KEYS))
            for tk, (old, new) in sp["mutants"].items():
                self.assertIn(old, sp["source"], f"{sp['id']} missing mutant {tk}")
                self.assertNotEqual(old, new)

    def test_gate1_dry_run_offline(self):
        import subprocess, sys
        with tempfile.TemporaryDirectory() as tmp:
            cfg = Path(tmp) / "models.json"
            cfg.write_text(json.dumps({
                "claude-opus-5-5": {
                    "api": "anthropic", "key_env": "ANTHROPIC_API_KEY",
                    "max_input_tokens": 200000, "input_usd_per_million": "15", "output_usd_per_million": "75",
                },
                "gpt-6.2-astra": {
                    "api": "openai", "key_env": "OPENAI_API_KEY",
                    "max_input_tokens": 200000, "input_usd_per_million": "10", "output_usd_per_million": "40",
                },
            }))
            import io, contextlib
            buf = io.StringIO()
            with patch.object(sys, "argv", ["gate1.py", "--items", "M06", "M09",
                                            "--models", "claude-opus-5-5", "gpt-6.2-astra",
                                            "--model-config", str(cfg), "--cap", "100",
                                            "--out", str(Path(tmp) / "out"), "--dry-run"]), \
                    patch.object(gate1, "tokens", return_value=10), contextlib.redirect_stdout(buf):
                self.assertEqual(gate1.main(), 0)
            self.assertIn("nominal_calls=16", buf.getvalue())
            # A sealed item uses only its public size match for this estimate.
            argv = ["gate1.py", "--items", "S01", "--dry-run-proxy", "S01", "M06",
                    "--models", "claude-opus-5-5", "gpt-6.2-astra", "--pair", "claude-opus-5-5", "gpt-6.2-astra",
                    "--model-config", str(cfg), "--provider-cap", "openai", "18", "--cap", "100",
                    "--out", str(Path(tmp) / "out"), "--credentials-file", "absent", "--dry-run"]
            buf = io.StringIO()
            with patch.object(sys, "argv", argv), patch.object(gate1, "tokens", return_value=10), contextlib.redirect_stdout(buf):
                self.assertEqual(gate1.main(), 0)
            self.assertIn("nominal_calls=3 optional_repairs=1", buf.getvalue())
            self.assertIn("gpt-6.2-astra calls=2", buf.getvalue())
            self.assertFalse((Path(tmp) / "out").exists())

    def test_per_model_output_cap_alias_and_reused_accounts(self):
        import io, contextlib, sys
        body = api.request_spec("claude-opus-5-5-medium",
                                {"api": "anthropic", "model": "claude-opus-5-5", "effort": "medium",
                                 "max_output_tokens": 32768}, [], "dummy")[2]
        self.assertEqual((body["model"], body["max_tokens"], body["output_config"]),
                         ("claude-opus-5-5", 32768, {"effort": "medium"}))
        gem = api.request_spec("gemini-4-carbon", {"api": "gemini", "max_output_tokens": 32768}, [], "dummy")[2]
        self.assertEqual(gem["generationConfig"]["maxOutputTokens"], 32768)
        with tempfile.TemporaryDirectory() as tmp:
            ref = Path(tmp) / "ref" / "accounts"
            ref.mkdir(parents=True)
            (ref / "M06.claude-opus-5-5.md").write_text("## Setting\nPure mathematical description.\n")
            (ref / "M06.claude-opus-5-5.gate.json").write_text(json.dumps({"first": {"admissible": True, "reason": None}}))
            cfg = Path(tmp) / "models.json"
            cfg.write_text(json.dumps({
                "claude-opus-5-5": {"api": "anthropic", "key_env": "ABSENT_WRITER_KEY",
                                    "max_input_tokens": 200000, "input_usd_per_million": "4", "output_usd_per_million": "20"},
                "gemini-4-carbon": {"api": "gemini", "key_env": "TEST_READER_KEY", "max_input_tokens": 1000000,
                                    "max_output_tokens": 32768, "input_usd_per_million": "3", "output_usd_per_million": "15"},
            }))
            buf = io.StringIO()
            argv = ["gate1.py", "--items", "M06", "--accounts-from", str(ref.parent),
                    "--models", "claude-opus-5-5", "gemini-4-carbon", "--pair", "claude-opus-5-5", "gemini-4-carbon",
                    "--model-config", str(cfg), "--cap", "10", "--out", str(Path(tmp) / "out"), "--dry-run"]
            with patch.object(sys, "argv", argv), patch.object(gate1, "tokens", return_value=10), contextlib.redirect_stdout(buf):
                self.assertEqual(gate1.main(), 0)
            self.assertIn("nominal_calls=2 optional_repairs=0", buf.getvalue())
            self.assertIn("gemini-4-carbon calls=2", buf.getvalue())
            self.assertNotIn("claude-opus-5-5 calls=", buf.getvalue())
            # Empty MAX_TOKENS informalization fails gate and skips paid repair turn.
            out_dir = Path(tmp) / "live_out"
            argv_live = ["gate1.py", "--items", "M06", "--models", "gemini-4-carbon",
                         "--model-config", str(cfg), "--cap", "10", "--out", str(out_dir)]
            fake_calls = []
            def fake_call(model, prompt, path):
                fake_calls.append(Path(path).name)
                return {"content": "", "finish_reason": "MAX_TOKENS", "usage": {}}
            with patch.object(sys, "argv", argv_live), patch.dict(os.environ, TEST_READER_KEY="dummy"),                     patch.object(api.Client, "call", side_effect=fake_call),                     patch.object(api.Client, "totals", return_value=(0, 0)),                     contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(gate1.main(), 0)
            self.assertEqual(fake_calls, ["M06.informalize.gemini-4-carbon.json", "M06.control.gemini-4-carbon.json"])
            gate_saved = json.loads((out_dir / "accounts" / "M06.gemini-4-carbon.gate.json").read_text())
            self.assertFalse(gate_saved["first"]["admissible"])
            self.assertEqual(gate_saved["repair_skipped"], "max_tokens_empty")


if __name__ == "__main__":
    unittest.main()
