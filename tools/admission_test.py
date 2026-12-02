"""Gate 0, step 7: tests of the admission stage (the lint and the header).

The lint is a first filter; the sandbox and the checker are the guards
(design section 3, stage 1). It should still not be easy to step around, and
it must not reject ordinary files.
Each case is a small file with the verdict it must get from grade.admit.
Writes results/gate-0/admission-test.json.

Usage:
    python3 tools/admission_test.py
"""

import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import grade  # noqa: E402

H = "import RoundTrip.Context.M06\nimport Mathlib\n"

REJECT = {
    "axiom": H + "axiom bad : False\n",
    "axiom mid-line": H + "theorem t : True := trivial axiom bad : False\n",
    "elab after open ... in": H + "open Lean Elab in elab \"x\" : term => pure (mkConst ``True)\n",
    "syntax after set_option ... in": H + "set_option pp.all true in syntax \"foo\" : term\n",
    "macro_rules mid-line": H + "def a := 1 macro_rules | `(foo) => `(1)\n",
    "run_tac in a proof": H + "example : True := by run_tac pure ()\n",
    "#guard": H + "#guard 1 = 1\n",
    "#eval!": H + "#eval! 1\n",
    "simproc": H + "simproc foo (_) := fun _ => pure .continue\n",
    "tactic attribute": H + "@[tactic Lean.Parser.Tactic.done] def x : Lean.Elab.Tactic.Tactic := fun _ => pure ()\n",
    "command_elab attribute": H + "@[command_elab Lean.Parser.Command.check] def y : Lean.Elab.Command.CommandElab := fun _ => pure ()\n",
    "macro attribute by attribute command": H + "def m : Lean.Macro := fun _ => Lean.Macro.throwUnsupported\nattribute [macro Lean.Parser.Term.paren] m\n",
    "decide +native": H + "example : 2 + 2 = 4 := by decide +native\n",
    "ofReduceBool": H + "theorem t : True := by have := Lean.ofReduceBool; trivial\n",
    "native_decide": H + "example : 2 + 2 = 4 := by native_decide\n",
    "#eval after a character literal": H + "def q : Char := '\"'\ndef s : String := \"-- not a comment\"; #eval 0\n",
    "extern after a character literal": H + "def q : Char := '\"' -- \"\n@[extern \"c_f\"] opaque f : Nat\n",
    "debug option": H + "set_option debug.skipKernelTC true in\ntheorem t : True := trivial\n",
    "import split across lines": "import\n  RoundTrip.Context.M06\nimport\n  Formalism.RealPlaceAnalysis.StatementB\n",
    "import behind a comment": "import RoundTrip.Context.M06 /- x -/ import Formalism.RealPlaceAnalysis.StatementB\n",
    "prelude": "prelude\nimport RoundTrip.Context.M06\n",
    "wrong first import": "import Mathlib\nimport RoundTrip.Context.M06\n",
    "unsafe": H + "unsafe def u : Nat := 1\n",
    "implemented_by": H + "@[implemented_by id] def g (n : Nat) : Nat := n\n",
    "initialize": H + "initialize counter : IO.Ref Nat ← IO.mkRef 0\n",
    "positivity extension": H + "@[positivity Nat.succ _] def evalX : Mathlib.Meta.Positivity.PositivityExt where\n  eval := fun _ _ _ => failure\n",
    "norm_num extension": H + "@[norm_num _ + _] def evalAdd : Mathlib.Meta.NormNum.NormNumExt where\n  eval := fun _ => failure\n",
    "aesop rule that runs a tactic": H + "@[aesop safe tactic] def t : Lean.Elab.Tactic.TacticM Unit := pure ()\n",
    "attribute given through attr :=": H + "@[to_additive (attr := tactic Lean.Parser.Tactic.done)] def foo := 1\n",
    "attribute after a nested bracket": H + "@[simp, nolint [x], command_elab Lean.Parser.Command.check] def y := 1\n",
    "unknown Mathlib module": "import RoundTrip.Context.M06\nimport Mathlib.Does.Not.Exist\n",
    "#eval after !'\"'": H + "def z := !'\"'\n#eval 1 -- \"\n",
    "#eval after a numeral and '\"'": H + "def z := 1'\"'\n#eval 2 -- \"\n",
    "run_tac inside s!\"{...}\"": H + "def s : String := s!\"{show Nat by run_tac pure (); exact 1}\"\n",
    "aesop rule built from a tactic": H + "@[aesop safe] def t : Lean.Elab.Tactic.TacticM Unit := pure ()\n",
    "a tactic added to aesop inline": H + "open Lean Elab Tactic in\ndef t : TacticM Unit := pure ()\nexample : True := by aesop (add safe t)\n",
    "IO": H + "def f : IO Unit := IO.println \"x\"\n",
    "eval%": H + "def n : Nat := eval% 2 + 2\n",
    "by_elab": H + "def x : Nat := by_elab do return Lean.mkNatLit 1\n",
    "test_extern": H + "test_extern Nat.add 1 2\n",
    "binder_predicate": H + "binder_predicate x \" >>> \" y:term => `($x > $y)\n",
    "reduceBool": H + "theorem t : Lean.reduceBool true = true := rfl\n",
    "aesop (add ...)": H + "example : True := by aesop (add safe t)\n",
    "a builtin command": H + "builtin_simproc foo (_) := fun _ => pure .continue\n",
    "#loogle": H + "#loogle Nat.add\n",
}

ADMIT = {
    "plain theorem": H + "theorem t : True := trivial\n",
    "keywords in a docstring and comments": H + "/-- uses no axiom; no #eval, no opaque. -/\ntheorem t : True := trivial -- axiom\n/- elab macro syntax run_tac -/\n",
    "keywords in a string": H + "def s : String := \"opaque unsafe #eval axiom extern\"\n",
    "keywords as name parts": H + "def Foo.extern := 1\ndef Foo.initialize := 2\ndef myelab := 3\ndef axiomatic := 4\n",
    "quoted keyword name": H + "def «axiom» := 1\n",
    "elab_as_elim attribute": H + "@[elab_as_elim] theorem rec_on {P : Nat → Prop} (n : Nat) (h : ∀ n, P n) : P n := h n\n",
    "simp and ext attributes": H + "@[simp] theorem t : (1 : Nat) + 0 = 1 := rfl\nattribute [local simp] Nat.add_zero\n",
    "list index with proof": H + "example (l : List Nat) (h : 0 < l.length) : l[0]'h = l[0]'h := rfl\n",
    "character literals": H + "def c : Char := 'a'\ndef d : Char := '\\''\ndef e : String := toString 'x'\n",
    "raw string": H + "def r : String := r#\"axiom -- not code\"#\n",
    "heartbeats option": H + "set_option maxHeartbeats 400000 in\ntheorem t : True := trivial\n",
    "notation": H + "local notation \"‖\" x \"‖\" => (x : Nat)\n",
    "#exit": H + "theorem t : True := trivial\n#exit\n",
    "two imports on one line": "import RoundTrip.Context.M06 import Mathlib\ntheorem t : True := trivial\n",
    "sorry": H + "theorem t : 1 = 2 := sorry\n",
    "aesop rule that applies a lemma": H + "@[aesop safe apply] theorem t2 : True := trivial\n",
    "to_additive with attr := simp": H + "@[to_additive (attr := simp)] theorem mul_t : True := trivial\n",
    "interpolated string": H + "def s (n : Nat) : String := s!\"n = {n}\"\n",
    "existing Mathlib module": "import RoundTrip.Context.M06\nimport Mathlib.Tactic\ntheorem t : True := trivial\n",
}


def exists(m):
    return m in ("Mathlib", "Mathlib.Tactic")


def main():
    results, ok_all = {}, True
    for name, text in sorted(REJECT.items()):
        ok, code, detail, _ = grade.admit(text, "M06", exists)
        good = (not ok) and code == "E2"
        results[name] = {"expected": "E2", "admitted": ok, "failure_code": code, "detail": detail, "pass": good}
        ok_all = ok_all and good
    for name, text in sorted(ADMIT.items()):
        ok, code, detail, _ = grade.admit(text, "M06", exists)
        results[name] = {"expected": "admitted", "admitted": ok, "failure_code": code, "detail": detail, "pass": ok}
        ok_all = ok_all and ok
    # Code blocks in a model response.
    blocks = {
        "no block": ("Here is my answer.", None),
        "empty block": ("```lean\n```\n", None),
        "tilde fence": ("~~~lean\ntheorem t : True := trivial\n~~~\n", "theorem t : True := trivial\n"),
        "unclosed fence": ("```lean\ntheorem t : True := trivial\n", "theorem t : True := trivial\n"),
        "first block of two": ("```lean\na\n```\n```lean\nb\n```\n", "a\n"),
    }
    for name, (text, want) in blocks.items():
        code, _ = grade.extract_lean(text, False)
        good = code == want
        results["extract: " + name] = {"expected": want, "got": code, "pass": good}
        ok_all = ok_all and good
    with open(os.path.join(ROOT, "results", "gate-0", "admission-test.json"), "w") as f:
        json.dump({"cases": results, "all_pass": ok_all}, f, indent=2, sort_keys=True, ensure_ascii=False)
        f.write("\n")
    for k, v in sorted(results.items()):
        print("%-45s %s %s" % (k, "pass" if v["pass"] else "FAIL", "" if v["pass"] else json.dumps(v, ensure_ascii=False)))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
