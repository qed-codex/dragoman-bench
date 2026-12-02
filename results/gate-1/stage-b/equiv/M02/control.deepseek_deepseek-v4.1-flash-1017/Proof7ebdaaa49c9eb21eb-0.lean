import RoundTripEquiv7ebdaaa49c9eb21eb
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's Formalism.BasicNotions.FactBuUnique equal to the original's?
-- The original's value:
-- ∀ (D : Formalism.BasicNotions.D7),
--   Formalism.BasicNotions.Rows.BuDef D.what₂ →
--     (∀ (x : D.what₂.EE),
--         Exists fun F =>
--           And (SetLike.instMembership.mem (D.what₂.V0 D.what₂.mu0) F) (Eq (LinearMap.instFunLike.coe D.iota0 F) x)) →
--       ∀ (B' : (u : D.what₂.Word) → D.what₂.Mu u → D.what₂.EE → Complex),
--         (∀ (u : D.what₂.Word) (φ : D.what₂.Mu u) (F : D.what₂.Amb D.what₂.mu0),
--             SetLike.instMembership.mem (D.what₂.V0 D.what₂.mu0) F →
--               Eq (D.what₂.perCol u D.what₂.mu0 φ F) (B' u φ (LinearMap.instFunLike.coe D.iota0 F))) →
--           Eq B' D.what₂.Bu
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
