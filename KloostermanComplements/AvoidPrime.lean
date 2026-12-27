module

public import KloostermanComplements.ShortDirection
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An auxiliary prime avoiding an integer of polynomial size -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

theorem bertrand (X : ℝ) (hx : 1 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ X < (p:ℝ) ∧ (p:ℝ) ≤ 2*X := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊X⌋₊
    (Nat.floor_pos.mpr hx).ne'
  have hn : 0 ≤ X := by linarith
  have he : (p:ℝ) ≤ 2*⌊X⌋₊ := by exact_mod_cast h₂
  exact ⟨p,hp,(Nat.floor_lt hn).mp h₁,by linarith [Nat.floor_le hn]⟩

/-- At each obstructed step the remaining integer loses a factor larger than X. -/
theorem avoiding (m : ℕ) {X : ℝ} (hx : 1 ≤ X) {z : ℤ} (hz : z ≠ 0)
    (h : |(z:ℝ)| < X^m) :
    ∃ p : ℕ, p.Prime ∧ X < (p:ℝ) ∧ (p:ℝ) ≤ 2^m*X ∧ ¬ (p:ℤ) ∣ z := by
  induction m generalizing X z with
  | zero =>
    rw [pow_zero] at h
    exact (h.not_ge (by exact_mod_cast Int.one_le_abs hz)).elim
  | succ m ih =>
    obtain ⟨p,hp,h₁,h₂⟩ := bertrand X hx
    by_cases hd : (p:ℤ) ∣ z
    · obtain ⟨y,rfl⟩ := hd
      have hy : y ≠ 0 := right_ne_zero_of_mul hz
      have hp₁ := hx.trans h₁.le
      have hp₀ : (0:ℝ) < p := by linarith
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp₀] at h
      have hh : |(y:ℝ)| < (p:ℝ)^m := by
        apply lt_of_mul_lt_mul_left _ hp₀.le
        rw [← pow_succ']
        exact h.trans_le (pow_le_pow_left₀ (by linarith) h₁.le _)
      obtain ⟨q,hq,hl,hu,hn⟩ := ih hp₁ hy hh
      refine ⟨q,hq,h₁.trans hl,?_,?_⟩
      · rw [pow_succ,mul_assoc]
        exact hu.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
      · intro H
        have hqp := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd H).resolve_right hn
        have hyp := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp hqp)
        exact hl.not_ge (Nat.cast_le.mpr hyp)
    refine ⟨p,hp,h₁,h₂.trans ?_,hd⟩
    rw [pow_succ,mul_assoc]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))

end Plane

end
end
end Complements
