module

public import KloostermanComplements.MeanShare
public import KloostermanComplements.FittingPackets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 8.1 with the optimized finite power budget -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p] [NeZero T] [NeZero R]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {U : ℝ} {ℓ : ZMod p}

theorem finite_window [Fact p.Prime] (w : Growth p M N S C D B Q)
    (hz : D^12 ≤ Z) (hz' : Z ≤ D^32) (hq : D*Z^37 ≤ Q)
    (hzl : D^30*S^6 ≤ Z) (hb : D^30*S^8 ≤ B)
    (hℓ : ℓ ≠ 0) (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ) :
    moving M N S g ℓ b ≤ spreadCost C/S := by
  obtain ⟨hh,ht,hr⟩ := w.aspect.nonzero
  obtain ⟨hr',hrt,hR⟩ := w.lengths
  obtain ⟨hu,hU⟩ := w.interval
  have he := independent_mean w.packets w.aspect.scales hz hz' hq hzl hb
    hℓ hg hf b hu hU
  exact final_window (strip w.aspect.large) w.hm w.mn w.toModulus.hc w.sp
    w.large_window hR hr' hrt w.d hg b he

theorem lemma_8_1 [Fact p.Prime] (hp : Modulus p M N C S)
    (hs : 10^10 ≤ S) (hc : 10*C ≤ S) (hm : S^5794174 ≤ M)
    (hℓ : ℓ ≠ 0) (hg : UnitBound g) (hf : gowersNorm 2 g ≤ 1/S^1487073) (b : ℤ → ℝ) :
    moving M N S g ℓ b ≤ spreadCost C/S := by
  have ho := hp.scale.one
  have ht := zero_lt_one.trans_le ho
  have w : Growth p M N S C (S^512) (S^15368) (S^569054) := by
    refine ⟨hp,hc,hs,le_rfl,one_le_pow₀ ho,pow_le_pow_right₀ ho (by decide),?_,?_⟩
    · rw [← pow_mul]
      exact (pow_le_pow_right₀ ho (by decide : 512*1568 ≤ 5794174)).trans hm
    rw [← pow_mul,← pow_add]
    exact hm
  have hflat : flat g (S^15368) (S^569054) := by
    unfold flat
    rw [← pow_mul,← pow_mul,← pow_add,show 569054*2+15368*313 = 1487073*4 by decide,pow_mul]
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) (gowersNorm_nonneg 1 _))
      ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by field_simp))
  refine finite_window (Z := S^15366) w ?_ ?_ ?_ ?_ ?_ hℓ hg hflat b
  · rw [← pow_mul];exact pow_le_pow_right₀ ho (by decide)
  · rw [← pow_mul];exact pow_le_pow_right₀ ho (by decide)
  · rw [← pow_mul,← pow_add]
  · rw [← pow_mul,← pow_add]
  · rw [← pow_mul,← pow_add]

end Products

end
end
end Complements
