import RoundTripEquiv63695de42d26ba5eb
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's ReciprocityTheory.ChartRestriction.G.Geo.Tor.QkPullExistsSt equal to the original's?
-- The original's value:
-- ∀ (R R' : Type) [inst : CommRing R] [inst_1 : IsDomain R] [inst_2 : CommRing R'] [inst_3 : IsDomain R']
--   (φ : RingHom R R') (D : ReciprocityTheory.ChartRestriction.G.Out.DegPre R)
--   (D' : ReciprocityTheory.ChartRestriction.G.Out.DegPre R')
--   (hD : ReciprocityTheory.ChartRestriction.G.Out.IsPullDeg φ D D') (F : Type) [inst_4 : Field F]
--   [inst_5 : Algebra (FractionRing R) F] [inst_6 : Algebra (FractionRing R') F],
--   (∀ (r : R),
--       Eq
--         (RingHom.instFunLike.coe (inst_5.algebraMap (FractionRing R) F)
--           (RingHom.instFunLike.coe (OreLocalization.instAlgebra.algebraMap R (FractionRing R)) r))
--         (RingHom.instFunLike.coe (inst_6.algebraMap (FractionRing R') F)
--           (RingHom.instFunLike.coe (OreLocalization.instAlgebra.algebraMap R' (FractionRing R'))
--             (RingHom.instFunLike.coe φ r)))) →
--     ∀ (k : Nat) (p' : ReciprocityTheory.ChartRestriction.G.Out.QkPt D' F k),
--       Exists fun p =>
--         And (Eq p'.y (EquivLike.toFunLike.coe hD.xe.symm p.y))
--           (ReciprocityTheory.ChartRestriction.G.Out.IsPullGtF φ hD F p.g p'.g)
-- The candidate's value:
-- True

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
