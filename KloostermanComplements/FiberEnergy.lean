module

public import KloostermanComplements.ShiftMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting multiplicities and their contribution to the Fourier estimate -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Spectrum Shifts Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q] {V W : ZMod q → ℂ} {ν : ℝ}

def countAt (r : ZMod q → ZMod q) (t : ZMod q) : ℝ :=
  ∑ x, if r x = t then 1 else 0

def collisions (r : ZMod q → ZMod q) := 𝔼 t, (countAt r t)^2

theorem countAt_nn (r : ZMod q → ZMod q) (t : ZMod q) : 0 ≤ countAt r t :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem coarea (r : ZMod q → ZMod q) (f : ZMod q → ℝ) :
    (𝔼 h, f (r h)) = 𝔼 t, countAt r t * f t := by
  simp only [Fintype.expect_eq_sum_div_card,countAt,sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun h _ => by simp

theorem coarea_complex (r : ZMod q → ZMod q) (f : ZMod q → ℂ) :
    (𝔼 h, f (r h)) = 𝔼 t, (countAt r t:ℂ) * f t := by
  simp only [Fintype.expect_eq_sum_div_card,countAt,Complex.ofReal_sum,sum_mul,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  congr 1
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun h _ => by simp

theorem collisions_eq (r : ZMod q → ZMod q) :
    collisions r = 𝔼 h, ∑ z, if r z = r h then (1:ℝ) else 0 := by
  rw [collisions]
  simp_rw [sq]
  exact (coarea r (countAt r)).symm

def test (V : ZMod q → ℂ) (r : ZMod q → ZMod q) (t : ZMod q) :=
  𝔼 z, V (r z-t) * star (V (r z))

def testWeight (V : ZMod q → ℂ) (r : ZMod q → ZMod q) (t : ZMod q) :=
  (countAt r t:ℂ) * star (V t)

theorem as_pairing (V : ZMod q → ℂ) (r : ZMod q → ZMod q) :
    test V r = pairingShift V (testWeight V r) := by
  funext t
  rw [test,coarea_complex r (fun x => V (x-t)*star (V x))]
  exact expect_congr rfl fun x _ => by unfold testWeight;ring

theorem test_unit (hv : UnitBound V) (r : ZMod q → ZMod q) : UnitBound (test V r) := by
  intro t
  refine mean_unit fun z => ?_
  rw [norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hv _)

theorem test_energy (hv : UnitBound V) (hp : ∀ ξ, ‖ft V ξ‖ ≤ ν)
    (r : ZMod q → ZMod q) :
    (𝔼 t, ‖test V r t‖^2) ≤ ν^2 * collisions r := by
  rw [as_pairing]
  refine (pairing_energy hp _).trans (mul_le_mul_of_nonneg_left
    (expect_le_expect fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _))
  rw [testWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (countAt_nn r t),
    norm_star]
  exact mul_le_of_le_one_right (countAt_nn r t) (hv t)

theorem repeated_test (hv : UnitBound V) (hp : ∀ ξ, ‖ft V ξ‖ ≤ ν)
    (r : ZMod q → ZMod q) :
    (𝔼 h, ‖test V r (r h)‖^2) ≤ ν * collisions r := by
  have hn := (norm_nonneg _).trans (hp 0)
  have hc : 0 ≤ collisions r := expect_nonneg fun _ _ => sq_nonneg _
  have ht : (𝔼 t, (‖test V r t‖^2)^2) ≤ ν^2 * collisions r := by
    refine le_trans (expect_le_expect fun t _ => ?_) (test_energy hv hp r)
    rw [sq (‖_‖^2)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (test_unit hv r t))
  rw [coarea r (fun t => ‖test V r t‖^2)]
  apply le_of_sq_le_sq _ (mul_nonneg hn hc)
  refine (expect_mul_sq_le_sq_mul_sq univ (countAt r) (fun t => ‖test V r t‖^2)).trans ?_
  exact (mul_le_mul_of_nonneg_left ht hc).trans_eq (by ring)

end LocalCube

end
end
end Complements
