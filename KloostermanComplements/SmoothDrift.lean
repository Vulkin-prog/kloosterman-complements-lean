module

public import KloostermanComplements.Parabola
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling the translation of a product of four slow factors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Shifts

variable {q d : ℕ} [NeZero q] [NeZero d] {V : ZMod q → ℂ}
  {W : ZMod d → ℂ} {ε : ℝ}

def drift (V : ZMod q → ℂ) (z : ZMod q) :=
  𝔼 x, ‖V (x+z) - V x‖

theorem drift_nn (V : ZMod q → ℂ) (z : ZMod q) : 0 ≤ drift V z :=
  expect_nonneg fun _ _ => norm_nonneg _

theorem drift_next (V : ZMod q → ℂ) (z w : ZMod q) :
    drift V (z+w) ≤ drift V z + drift V w := by
  have he : (𝔼 x, ‖V (x+z+w)-V (x+z)‖) = drift V w :=
    Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
  rw [add_comm (drift V z),← he,drift,drift,← expect_add_distrib]
  exact expect_le_expect fun x _ => by rw [← add_assoc]; apply norm_sub_le_norm_sub_add_norm_sub

theorem drift_multiple (V : ZMod q → ℂ) (m : ℕ) :
    drift V m ≤ m * drift V 1 := by
  induction m with
  | zero => simp [drift]
  | succ m ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
    exact (drift_next V m 1).trans (add_le_add ih le_rfl)

theorem product_lip {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * star b - c * star d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*star b - c*star d = (a-c)*star d + a*star (b-d) by rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

omit [NeZero q] in
theorem derivative_bounded (hv : UnitBound V) (z : ZMod q) :
    UnitBound (multiplicativeDerivative V z) := by
  intro x
  rw [multiplicativeDerivative,norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hv _)

theorem derivative_drift (hv : UnitBound V) (h z : ZMod q) :
    drift (multiplicativeDerivative V h) z ≤ 2*drift V z := by
  have he : (𝔼 x, ‖V (x+h+z)-V (x+h)‖) = drift V z :=
    Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  rw [two_mul,← he]
  conv_rhs => lhs;rw [he,drift]
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [multiplicativeDerivative,multiplicativeDerivative,add_right_comm x z h]
  exact product_lip (hv _) (hv _)

def four (V : ZMod q → ℂ) (h k : ZMod q) :=
  multiplicativeDerivative (multiplicativeDerivative V h) k

omit [NeZero q] in
theorem four_unit (hv : UnitBound V) (h k : ZMod q) : UnitBound (four V h k) :=
  derivative_bounded (derivative_bounded hv h) k

theorem four_drift (hv : UnitBound V) (h k z : ZMod q) :
    drift (four V h k) z ≤ 4 * drift V z := by
  refine (derivative_drift (derivative_bounded hv h) k z).trans ?_
  linarith [derivative_drift hv h z]

end LocalCube

end
end
end Complements
