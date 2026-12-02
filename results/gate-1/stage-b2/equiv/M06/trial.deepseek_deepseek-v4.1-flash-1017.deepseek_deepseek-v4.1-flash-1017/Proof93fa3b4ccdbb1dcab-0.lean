import RoundTripEquiv93fa3b4ccdbb1dcab
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's Formalism.REAL.QSkewCol equal to the original's?
-- The original's value:
-- ∀ (A : Type) [inst : Ring A] [inst_1 : Algebra Complex A] (n t : Nat) (E : Fin n → Fin n → A),
--   Formalism.REAL.GlRel E →
--     ∀ (a b : Fin t → Fin n) (τ : Equiv.Perm (Fin t)) (u : Complex),
--       Eq (Formalism.REAL.qminor E a (Function.comp b (EquivLike.toFunLike.coe τ)) u)
--         (instHMul.hMul (MonoidHom.instFunLike.coe Equiv.Perm.sign τ).val.cast (Formalism.REAL.qminor E a b u))
-- The candidate's value:
-- ∀ (A : Type) [inst : Ring A] [inst_1 : Algebra Complex A] (n t : Nat) (E : Fin n → Fin n → A),
--   Formalism.REAL.GlRel E →
--     ∀ (a b : Fin t → Fin n) (τ : Equiv.Perm (Fin t)) (u : Complex),
--       Eq (@RoundTripCandidate.Formalism.REAL.qminor A inst inst_1 n t E a (fun k => b (EquivLike.toFunLike.coe τ k)) u)
--         (instHMul.hMul (MonoidHom.instFunLike.coe Equiv.Perm.sign τ).val.cast
--           (@RoundTripCandidate.Formalism.REAL.qminor A inst inst_1 n t E a b u))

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
