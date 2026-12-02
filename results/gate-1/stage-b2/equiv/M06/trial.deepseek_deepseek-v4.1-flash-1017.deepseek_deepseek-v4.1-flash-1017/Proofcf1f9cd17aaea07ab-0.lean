import RoundTripEquivcf1f9cd17aaea07ab
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's Formalism.REAL.QDetHW equal to the original's?
-- The original's value:
-- ∀ (V : Type) [inst : AddCommGroup V] [inst_1 : Module Complex V] (n : Nat) (E : Fin n → Fin n → Module.End Complex V)
--   (ν : Fin n → Complex) (v : V),
--   Formalism.REAL.GlRel E →
--     Formalism.REAL.IsHW E ν v →
--       ∀ (u : Complex),
--         Eq (LinearMap.instFunLike.coe (Formalism.REAL.qdet E u) v)
--           (instHSMul.hSMul (Finset.univ.prod fun k => instHAdd.hAdd (instHSub.hSub u k.val.cast) (ν k)) v)
-- The candidate's value:
-- ∀ (V : Type) [inst : AddCommGroup V] [inst_1 : Module Complex V] (n : Nat) (E : Fin n → Fin n → Module.End Complex V)
--   (ν : Fin n → Complex) (v : V),
--   Formalism.REAL.GlRel E →
--     Formalism.REAL.IsHW E ν v →
--       ∀ (u : Complex),
--         Eq
--           (LinearMap.instFunLike.coe
--             (@RoundTripCandidate.Formalism.REAL.qdet (Module.End Complex V) Module.End.instRing
--               (Module.End.instAlgebra Complex Complex V) n E u)
--             v)
--           (instHSMul.hSMul (Finset.univ.prod fun k => instHAdd.hAdd (instHSub.hSub u k.val.cast) (ν k)) v)

#print RoundTripEquiv.lhs
#print RoundTripEquiv.rhs

set_option Elab.async false
open Lean Elab Command in
elab "rt_attempt" a:command b:command : command => withoutModifyingEnv do
  elabCommand a
  elabCommand b
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p0 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  rfl
#print axioms RoundTripEquiv.p0
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p1 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  simp
#print axioms RoundTripEquiv.p1
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p2 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  omega
#print axioms RoundTripEquiv.p2
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p3 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  ring
#print axioms RoundTripEquiv.p3
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p4 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  grind
#print axioms RoundTripEquiv.p4
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p5 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  exact?
#print axioms RoundTripEquiv.p5
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p6 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  congr 1 <;> first | rfl | exact?
#print axioms RoundTripEquiv.p6
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p7 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  congr! <;> first | rfl | exact?
#print axioms RoundTripEquiv.p7
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p8 : @RoundTripEquiv.lhs = @RoundTripEquiv.rhs := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  simp <;> exact?
#print axioms RoundTripEquiv.p8
