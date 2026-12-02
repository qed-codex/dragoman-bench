import RoundTripEquivbbee95c8478cb25bb
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's Formalism.REAL.QComatrix equal to the original's?
-- The original's value:
-- ∀ (A : Type) [inst : Ring A] [inst_1 : Algebra Complex A] (m : Nat)
--   (E : Fin (instHAdd.hAdd m 1) → Fin (instHAdd.hAdd m 1) → A),
--   Formalism.REAL.GlRel E →
--     ∀ (u : Complex) (i l : Fin (instHAdd.hAdd m 1)),
--       Eq
--         (Finset.univ.sum fun j =>
--           instHMul.hMul
--             (instHMul.hMul (instHPow.hPow (-1) (instHAdd.hAdd i.val j.val)).cast
--               (Formalism.REAL.qminor E j.succAbove i.succAbove u))
--             (Formalism.REAL.Tm E (instHSub.hSub u m.cast) j l))
--         (ite (Eq i l) (Formalism.REAL.qdet E u) 0)
-- The candidate's value:
-- ∀ (A : Type) [inst : Ring A] [inst_1 : Algebra Complex A] (m : Nat)
--   (E : Fin (instHAdd.hAdd m 1) → Fin (instHAdd.hAdd m 1) → A),
--   Formalism.REAL.GlRel E →
--     ∀ (u : Complex) (i l : Fin (instHAdd.hAdd m 1)),
--       Eq
--         (Finset.univ.sum fun j =>
--           instHMul.hMul
--             (instHMul.hMul (instHPow.hPow (-1) (instHAdd.hAdd i.val j.val))
--               (@RoundTripCandidate.Formalism.REAL.qminor A inst inst_1 (instHAdd.hAdd m 1) m E j.succAbove i.succAbove
--                 u))
--             (Formalism.REAL.Tm E (instHSub.hSub u m.cast) j l))
--         (ite (Eq i l) (@RoundTripCandidate.Formalism.REAL.qdet A inst inst_1 (instHAdd.hAdd m 1) E u) 0)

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
