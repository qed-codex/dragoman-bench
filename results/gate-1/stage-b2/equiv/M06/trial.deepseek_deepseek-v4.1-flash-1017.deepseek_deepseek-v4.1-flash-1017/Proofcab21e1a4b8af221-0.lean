import RoundTripEquivcab21e1a4b8af221
import Lean.Elab.Command
import Mathlib.Tactic

-- Is the candidate's Formalism.REAL.Tm equal to the original's?
-- The original's value:
-- fun {A} [Ring A] [inst_1 : Algebra Complex A] {n} E u a b =>
--   instHAdd.hAdd (ite (Eq a b) (RingHom.instFunLike.coe (inst_1.algebraMap Complex A) u) 0) (E a b)
-- The candidate's value:
-- fun {A} [Ring A] [inst_1 : Algebra Complex A] {n} E u a b =>
--   ite (Eq a b) (instHAdd.hAdd (RingHom.instFunLike.coe (inst_1.algebraMap Complex A) u) (E a b)) (E a b)

#print RoundTripEquiv.lhs
#print RoundTripEquiv.rhs

set_option Elab.async false
open Lean Elab Command in
elab "rt_attempt" a:command b:command : command => withoutModifyingEnv do
  elabCommand a
  elabCommand b
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p0.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  rfl
#print axioms RoundTripEquiv.p0
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p1.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  simp
#print axioms RoundTripEquiv.p1
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p2.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  omega
#print axioms RoundTripEquiv.p2
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p3.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  ring
#print axioms RoundTripEquiv.p3
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p4.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  grind
#print axioms RoundTripEquiv.p4
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p5.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  exact?
#print axioms RoundTripEquiv.p5
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p6.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  congr 1 <;> first | rfl | exact?
#print axioms RoundTripEquiv.p6
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p7.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  congr! <;> first | rfl | exact?
#print axioms RoundTripEquiv.p7
rt_attempt
set_option maxHeartbeats 400000 in
theorem RoundTripEquiv.p8.{u_1} : @RoundTripEquiv.lhs.{u_1} = @RoundTripEquiv.rhs.{u_1} := by
  delta RoundTripEquiv.lhs RoundTripEquiv.rhs
  repeat (apply funext; intro)
  try dsimp only
  simp <;> exact?
#print axioms RoundTripEquiv.p8
