import RoundTripEquivc52d4b16c737ec98
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's GlobalTheory.SplitFlip.diagGL equal to the original's?
-- The original's value:
-- fun {k} [Field k] {n} [Fintype n] [DecidableEq n] c =>
--   { val := Matrix.diagonal fun i => (c i).val, inv := Matrix.diagonal fun i => (Units.instInv.inv (c i)).val,
--     val_inv := ⋯, inv_val := ⋯ }
-- The candidate's value:
-- fun {k} [Field k] {n} [Fintype n] [DecidableEq n] c =>
--   let A := Matrix.diagonal fun i => (c i).val;
--   let B := Matrix.diagonal fun i => DivisionMonoid.toDivInvOneMonoid.toInvOneClass.inv (c i).val;
--   { val := A, inv := B, val_inv := ⋯, inv_val := ⋯ }

#print RoundTripEquiv.lhs
#print RoundTripEquiv.rhs

set_option Elab.async false
open Lean Elab Command in
elab "rt_attempt" a:command b:command : command => withoutModifyingEnv do
  elabCommand a
  elabCommand b
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p0.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  rfl
#print axioms RoundTripEquiv.p0
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p1.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  simp
#print axioms RoundTripEquiv.p1
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p2.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  omega
#print axioms RoundTripEquiv.p2
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p3.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  ring
#print axioms RoundTripEquiv.p3
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p4.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  grind
#print axioms RoundTripEquiv.p4
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p5.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  exact?
#print axioms RoundTripEquiv.p5
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p6.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  congr 1 <;> first | rfl | exact?
#print axioms RoundTripEquiv.p6
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p7.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  congr! <;> first | rfl | exact?
#print axioms RoundTripEquiv.p7
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p8.{u_1, u_2} : @RoundTripEquiv.lhs.{u_1, u_2} = @RoundTripEquiv.rhs.{u_1, u_2} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  simp <;> exact?
#print axioms RoundTripEquiv.p8
