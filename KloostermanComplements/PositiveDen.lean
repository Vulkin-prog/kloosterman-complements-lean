module

public import KloostermanComplements.PowerBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed denominators and integer evaluations without fraction reduction -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def positiveForm (A : Point) (d : ℤ) (hd : d ≠ 0) : Form :=
  ⟨d • A,d.natAbs^2,pow_pos (Int.natAbs_pos.mpr hd) _⟩

variable {A C x : Point} {d e t : ℤ} {T : ℝ}

theorem scaled_value (A x : Point) (d : ℤ) : dot (d • A) x = d*dot A x := by
  simp [dot];ring

theorem positive_value (hd : d ≠ 0) (hh : dot A x = d*t) :
    (positiveForm A d hd).value x = t := by
  have he : (d.natAbs:ℤ)^2 = d^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hz : ((d.natAbs^2:ℕ):ℚ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hd))
  simp only [Form.value,positiveForm,div_eq_iff hz]
  change ((dot (d • A) x:ℤ):ℚ) = (t:ℚ)*((d.natAbs^2:ℕ):ℚ)
  rw [scaled_value,hh]
  have hu := congrArg (Int.cast (R := ℚ)) (show d*(d*t) = t*(d.natAbs:ℤ)^2 by rw [he];ring)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_pow] at hu ⊢
  exact hu

theorem positive_det (hd : d ≠ 0) (he : e ≠ 0) (h : det A C ≠ 0) :
    det (positiveForm A d hd).num (positiveForm C e he).num ≠ 0 := by
  simp only [positiveForm,det_multiple,det_swap A (e • C)]
  rw [det_swap C A]
  exact mul_ne_zero hd (neg_ne_zero.mpr (mul_ne_zero he (neg_ne_zero.mpr h)))

theorem positive_bounds (hd : d ≠ 0) (ha : size A ≤ T) (hh : |(d:ℝ)| ≤ T) :
    size (positiveForm A d hd).num ≤ T^2 ∧ ((positiveForm A d hd).den:ℝ) ≤ T^2 := by
  simp only [positiveForm,size_mul,Nat.cast_pow]
  constructor
  · rw [sq];exact mul_le_mul hh ha (size_nonneg _) ((abs_nonneg _).trans hh)
  · have hl : (d.natAbs:ℝ) = |(d:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hl];exact pow_le_pow_left₀ (abs_nonneg _) hh _

end Amplification

end
end
end Complements
