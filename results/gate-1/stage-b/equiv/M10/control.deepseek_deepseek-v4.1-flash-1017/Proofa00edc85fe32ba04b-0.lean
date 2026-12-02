import RoundTripEquiva00edc85fe32ba04b
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's UpperTheory.Zero.LLC.RecTUnique equal to the original's?
-- The original's value:
-- ∀ (E Ω : Type) [inst : Field E] [inst_1 : NumberField E] [inst_2 : Field Ω] [inst_3 : Algebra E Ω]
--   [inst_4 : IsAlgClosure E Ω] (A : ValuationSubring Ω)
--   (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
--   (h : Formalism.ConjugateSelfDual.IsPlaceOver A w)
--   (rc rc' :
--     GlobalTheory.LocGL.IrrGL (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w) → GlobalTheory.WeilDeligne.WD h),
--   UpperTheory.Zero.LLC.IsRecT h rc →
--     UpperTheory.Zero.LLC.IsRecT h rc' →
--       ∀ (x : GlobalTheory.LocGL.IrrGL (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)),
--         UpperTheory.Zero.LLC.Good x → Eq (rc x) (rc' x)
-- The candidate's value:
-- ∀ (E Ω : Type) [inst : Field E] [inst_1 : NumberField E] [inst_2 : Field Ω] [inst_3 : Algebra E Ω]
--   [inst_4 : IsAlgClosure E Ω] (A : ValuationSubring Ω)
--   (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
--   (h : Formalism.ConjugateSelfDual.IsPlaceOver A w),
--   ExistsUnique fun rc => RoundTripCandidate.UpperTheory.Zero.LLC.IsRecT E Ω inst inst_1 inst_2 inst_3 inst_4 A w h rc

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
