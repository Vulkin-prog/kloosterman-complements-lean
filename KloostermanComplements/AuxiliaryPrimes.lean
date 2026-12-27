module

public import KloostermanComplements.BalancedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common interval of amplifying primes for all inputs -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

namespace Setting
variable (w : Setting) {p : ℤ}

def pool : Finset ℤ := (FreeNumerator.Amp.pool w.L).image (fun n : ℕ => (n:ℤ))

theorem pool_prime (hp : p ∈ w.pool) : Prime p ∧ w.L < (p:ℝ) ∧ (p:ℝ) ≤ 64*w.L := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have ha := FreeNumerator.Amp.pool_amp (w.xone.trans w.xL) (le_refl w.L)
  rw [Int.cast_natCast,Nat.prime_iff_prime_int.symm]
  exact ⟨ha.prime i hi,ha.large i hi,ha.small i hi⟩

theorem pool_pos (hp : p ∈ w.pool) : 0 < p := by
  exact_mod_cast w.Lpos.trans (w.pool_prime hp).2.1

theorem pool_large (hp : p ∈ w.pool) : w.x < (p:ℝ) :=
  w.xL.trans_lt (w.pool_prime hp).2.1

theorem pool_short (hp : p ∈ w.pool) : (p:ℝ) ≤ w.x*w.L :=
  (w.pool_prime hp).2.2.trans
    (mul_le_mul_of_nonneg_right (by linarith [w.big]) w.Lpos.le)

theorem pool_size : (w.pool.card:ℝ) ≤ w.x*w.L := by
  have hc : w.pool ⊆ Ioc (0:ℤ) ⌊w.x*w.L⌋ :=
    fun p hp => mem_Ioc.mpr ⟨w.pool_pos hp,Int.le_floor.mpr (w.pool_short hp)⟩
  refine (Nat.cast_le.mpr (card_le_card hc)).trans ?_
  have h := Int.floor_nonneg.mpr (mul_nonneg w.xp.le w.Lpos.le)
  rw [Int.card_Ioc,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg h]
  exact Int.floor_le _

theorem pool_enough : w.L ≤ (w.pool.card:ℝ)*w.x := by
  have he : w.pool.card = (FreeNumerator.Amp.pool w.L).card :=
    card_image_of_injective _ Int.ofNat_injective
  rw [he]
  have hp : 64 ≤ w.L := le_trans (by linarith [w.big]) w.xL
  have hh := FreeNumerator.Amp.pool_card hp
  exact le_trans (by linarith : w.L ≤ 4*w.L) <| hh.trans
    (mul_le_mul_of_nonneg_left ((Real.log_le_log w.Lpos w.Lle).trans w.scale.log)
      (by positivity))

theorem pool_not_a (hp : p ∈ w.pool) : ¬ p ∣ w.a := by
  intro hd
  have hb : (p:ℝ) ≤ |(w.a:ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr w.ne) (by
      rcases le_total 0 w.a with h|h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact dvd_neg.mpr hd)
  exact (w.pool_large hp).not_ge (hb.trans w.small)

end Setting

end Amplification

end
end
end Complements
