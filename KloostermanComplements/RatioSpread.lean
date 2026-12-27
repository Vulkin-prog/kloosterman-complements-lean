module

public import KloostermanComplements.SameMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing in the last ratio with both columns fixed -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {z y : Duo} {s : Finset Duo}

theorem Same.spacing_dvd (hz : Selected w z) (hy : Same w z y) (hr : ratio y.1 = ratio z.1) :
    minor w z ∣ (z.1.1.m.gcd (ratio z.1):ℤ)*(w.a^2*(ratio y.2 - ratio z.2)) := by
  have he := hy.eq_q
  have hh := hy.eq_Q
  rw [hr] at he hh
  have hm : minor w z ∣ z.1.1.m*(w.a*(ratio y.2 - ratio z.2)) :=
    ⟨y.1.1.q-z.1.1.q,by linear_combination hz.recover_q - he⟩
  have hb : minor w z ∣ companion w z.1*(w.a*(ratio y.2 - ratio z.2)) :=
    ⟨y.1.2.p*y.1.2.q-z.1.2.p*z.1.2.q,by linear_combination hz.recover_Q - hh⟩
  apply gcd_factor
  · convert dvd_mul_of_dvd_right hm w.a using 1
    ring
  · have hd := dvd_sub (dvd_mul_of_dvd_right hb z.1.1.q)
      (dvd_mul_of_dvd_right hm (z.1.2.q*z.1.2.p))
    convert hd using 1
    linear_combination -w.a*(ratio y.2-ratio z.2)*hz.first.second_identity

theorem Same.spacing (hz : Selected w z) (hy : Same w z y) (hr : ratio y.1 = ratio z.1)
    (hne : ratio y.2 ≠ ratio z.2) :
    w.L/(w.H^5*w.x^2) ≤ |(ratio y.2:ℝ)-ratio z.2| := by
  have hh := w.Hpos
  have hx := w.xp
  have hn := Int.gcd_pos_of_ne_zero_left (ratio z.1) hz.first.left.mpos.ne'
  have hu := real_dvd (mul_ne_zero (show (z.1.1.m.gcd (ratio z.1):ℤ) ≠ 0 by exact_mod_cast hn.ne')
    (mul_ne_zero (pow_ne_zero 2 w.ne) (sub_ne_zero.mpr hne))) (hy.spacing_dvd hz hr)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Int.cast_sub,
    abs_mul,Nat.abs_cast,abs_mul,abs_pow] at hu
  have ht := hz.large.le.trans (hu.trans (mul_le_mul hz.first.reduced
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) w.small 2)
      (abs_nonneg _)) (by positivity) hh.le))
  rw [div_le_iff₀ (by positivity)] at ht ⊢
  linarith

theorem ways_last_ratio {a : Duo} {r : ℤ}
    (h : ∀ i ∈ s, Same w a i ∧ ratio i.1 = r) :
    Ways s (fun z => ratio z.2) (w.x^14*w.H^5) := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 13) w.xone)
    (one_le_pow₀ (n := 5) w.HL)
  refine (separated _ (div_pos w.Lpos (show 0 < w.H^5*w.x^2 by positivity)) hr ?_ ?_).mono ?_
  · exact fun i hi => (h i hi).1.mem.last.ratio_size.trans_eq (by field_simp)
  · intro i hi j hj hn
    obtain ⟨ai,hri⟩ := h i hi
    obtain ⟨aj,hrj⟩ := h j hj
    exact (ai.transfer aj).spacing aj.mem (hri.trans hrj.symm) hn
  · exact (mul_le_mul_of_nonneg_right (show 6 ≤ w.x by linarith [w.big])
      (by positivity)).trans_eq (by ring)

end Amplification

end
end
end Complements
