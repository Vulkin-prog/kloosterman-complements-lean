module

public import KloostermanComplements.Gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integral spacing bound with a common divisor -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {m n d a b t : ℤ}

theorem gcd_factor (hm : d ∣ m*t) (hn : d ∣ n*t) : d ∣ (m.gcd n:ℤ)*t := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm m,mul_right_comm n]
  exact dvd_add (dvd_mul_of_dvd_left hm _) (dvd_mul_of_dvd_left hn _)

theorem real_dvd (ht : t ≠ 0) (hd : d ∣ t) : |(d:ℝ)| ≤ |(t:ℝ)| := by
  rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd ht

theorem gcd_gap (hd : d ≠ 0) (hne : a ≠ b) (h : d ∣ m*(a-b)) :
    |(d:ℝ)| ≤ (m.gcd d:ℝ)*|(a:ℝ)-b| := by
  have hp := Int.gcd_pos_of_ne_zero_right m hd
  have he := gcd_factor h (dvd_mul_right d (a-b))
  have hz : (m.gcd d:ℤ)*(a-b) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.ne') (sub_ne_zero.mpr hne)
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,abs_mul,Nat.abs_cast] using real_dvd hz he

theorem ratio_gap {w : Setting} {e : Link} (h : Good w e)
    (hne : a ≠ b) (hd : ratio e ∣ e.1.m*(a-b)) :
    w.L/w.H^2 ≤ |(a:ℝ)-b| := by
  have hh := w.Hpos
  rw [show w.L/w.H^2 = (w.L/w.H)/w.H by field_simp,div_le_iff₀ hh,mul_comm]
  exact h.long.trans ((gcd_gap h.rnz hne hd).trans
    (mul_le_mul_of_nonneg_right h.reduced (abs_nonneg _)))

end Amplification

end
end
end Complements
