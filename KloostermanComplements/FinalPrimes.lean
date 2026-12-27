module

public import KloostermanComplements.RatioSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Constraining the two remaining primes on a fixed matrix -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {z y a : Duo} {s : Finset Duo}

theorem Same.raw_q (hz : Selected w z) (hy : Same w z y)
    (hr : ratio y.1 = ratio z.1) (hr' : ratio y.2 = ratio z.2) :
    y.1.1.q = z.1.1.q := by
  apply mul_left_cancel₀ hz.ne
  rw [hy.eq_q,hr,hr',hz.recover_q]

theorem Same.raw_product (hz : Selected w z) (hy : Same w z y)
    (hr : ratio y.1 = ratio z.1) (hr' : ratio y.2 = ratio z.2) :
    y.1.2.p*y.1.2.q = z.1.2.p*z.1.2.q := by
  apply mul_left_cancel₀ hz.ne
  rw [← mul_assoc,← mul_assoc,hy.eq_Q,hr,hr',hz.recover_Q]

theorem ways_common_prime (hz : Selected w z)
    (h : ∀ i ∈ s, Same w z i ∧ ratio i.1 = ratio z.1 ∧ ratio i.2 = ratio z.2) :
    Ways s (fun i => i.1.2.p) (w.x^2) := by
  refine ways_dvd w _ (mul_ne_zero hz.first.right.qpos.ne' hz.first.right.ppos.ne')
    hz.first.right.prod_size ?_
  intro i hi
  obtain ⟨hy,hr,hr'⟩ := h i hi
  rw [mul_comm,← hy.raw_product hz hr hr']
  exact dvd_mul_right _ _

theorem Same.prime_gap (hz : Selected w z) (hy : Same w z y)
    (hr : ratio y.2 = ratio z.2) (hne : y.2.1.p ≠ z.2.1.p) :
    w.L/w.H^2 ≤ |(y.2.1.p:ℝ)-z.2.1.p| := by
  apply ratio_gap hz.last hne
  have he : ratio y.2 ∣ y.2.1.p*y.2.1.m - companion w y.2 := Linked.eliminates
  rw [hr,hy.m',hy.two] at he
  rw [mul_comm,sub_mul]
  simpa only [sub_sub_sub_cancel_right] using
    dvd_sub he (Linked.eliminates (w := w) (e := z.2))

theorem ways_last_prime {r : ℤ} (h : ∀ i ∈ s, Same w a i ∧ ratio i.2 = r) :
    Ways s (fun i => i.2.1.p) (w.x*w.H^2) := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 64)
    (one_le_pow₀ (n := 2) w.HL)
  refine (separated _ (div_pos w.Lpos (pow_pos hh 2)) hr ?_ ?_).mono ?_
  · intro i hi
    have hu := (h i hi).1.mem.last.left
    rw [abs_of_pos (by exact_mod_cast hu.ppos)]
    exact hu.psize.2.trans_eq (by field_simp)
  · intro i hi j hj hn
    obtain ⟨ai,hri⟩ := h i hi
    obtain ⟨aj,hrj⟩ := h j hj
    exact (ai.transfer aj).prime_gap aj.mem (hri.trans hrj.symm) hn
  · have hb : 384 ≤ w.x := by linarith [w.big]
    rw [← mul_assoc,show (6:ℝ)*64 = 384 by norm_num]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end Amplification

end
end
end Complements
