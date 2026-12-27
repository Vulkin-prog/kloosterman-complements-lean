module

public import KloostermanComplements.NormalizeSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small norm may occur in any of the three positions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {M N S C : ℝ} {a d ℓ β ξ : ZMod p}
  {m n h : ℤ} {F G H : ZMod p → ℂ} {A B : ℤ → ℂ}
variable {u v w : ZMod p}

theorem compare_averages (hm : 1 ≤ M) (hn : 1 ≤ N) (A B : ℤ → ℂ)
    (F G H : ZMod p → ℂ) (u v w : ZMod p) :
    ‖bilinear M N A B F G H u v w‖ ≤ 4 * ‖meanTriple M N A B F G H u v w‖ := by
  have hp := zero_lt_one.trans_le hm
  have hq := zero_lt_one.trans_le hn
  have he : bilinear M N A B F G H u v w =
      ((#(dyad M):ℂ) * ((#(dyad N):ℂ) * meanTriple M N A B F G H u v w)) /
        ((M:ℂ)*N) := by
    simp only [bilinear,meanTriple,mul_expect (dyad M) _ (#(dyad N):ℂ),card_mul_expect]
  rw [he,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp,abs_of_pos hq,div_le_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (dyad_bound hm) (dyad_bound hn)
    (by positivity) (by positivity)) (norm_nonneg _)).trans_eq (by ring)

def fourthCost (C : ℝ) : ℝ := 24*(1/2+2*spreadCost C)

theorem fourthCost_pos (C : ℝ) : 0 < fourthCost C := by
  have := spreadCost_positive C
  unfold fourthCost
  positivity

theorem small_third [Fact p.Prime] (hp : Modulus p M N C S)
    (hs : 10^10 ≤ S) (hc : 10*C ≤ S) (hm : S^5794174 ≤ M)
    (ha : ∀ i ∈ dyad M, ‖A i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖B j‖ ≤ 1)
    (hf : UnitBound F) (hg : UnitBound G) (hh : UnitBound H)
    (hu : w ≠ u) (hv : w ≠ v) (hw : gowersNorm 2 H ≤ 1/S^1487073) :
    ‖meanTriple M N A B F G H u v w‖^4 ≤ fourthCost C / S := by
  have hsp := zero_lt_one.trans_le hp.scale.one
  let d := w-v
  let t := (v-u)/d
  have hd : d ≠ 0 := sub_ne_zero.mpr hv
  have ht : d*t = v-u := mul_div_cancel₀ _ hd
  have hℓ : t+1 ≠ 0 := by
    intro he
    have he' : w-u = 0 := by
      calc
        _ = d*(t+1) := by rw [mul_add,mul_one,ht]; unfold d;ring
        _ = 0 := by rw [he,mul_zero]
    exact hu (sub_eq_zero.mp he')
  have hf' := stretch_unit hf d
  have hg' := stretch_unit hg d
  have hh' := stretch_unit hh d
  rw [normalize_triple hd ht (show w-v = d from rfl)]
  have he := lemma_8_1 hp hs hc hm hℓ hh' ((u_two_stretch hd H).trans_le hw)
    (best M N S (stretch d H) (t+1))
  refine (block_bound hp.hm (hp.hm.trans hp.mn) hsp ha hb hf' hg' hh' t).trans ?_
  unfold fourthCost
  linarith only [he,show (1:ℝ)/(2*S) = (1/2)/S by ring,
    show (24 * ((1:ℝ)/2 + 2*spreadCost C))/S = 24 * ((1/2)/S + 2 * (spreadCost C/S)) by ring]

theorem rotate (M N : ℝ) (A B : ℤ → ℂ) (F G H : ZMod p → ℂ) (u v w : ZMod p) :
    meanTriple M N A B F G H u v w = meanTriple M N A B G H F v w u := by
  have he (m n : ℤ) : triple F G H u v w m n = triple G H F v w u m n :=
    expect_congr rfl fun _ _ => by ring
  simp only [meanTriple,he]

theorem small_any [Fact p.Prime] (hp : Modulus p M N C S)
    (hs : 10^10 ≤ S) (hc : 10*C ≤ S) (hm : S^5794174 ≤ M)
    (ha : ∀ i ∈ dyad M, ‖A i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖B j‖ ≤ 1)
    (hf : UnitBound F) (hg : UnitBound G) (hh : UnitBound H)
    (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u)
    (hq : min (gowersNorm 2 F) (min (gowersNorm 2 G) (gowersNorm 2 H)) ≤ 1/S^1487073) :
    ‖meanTriple M N A B F G H u v w‖^4 ≤ fourthCost C / S := by
  rcases min_le_iff.mp hq with h|h
  · rw [rotate]
    exact small_third hp hs hc hm ha hb hg hh hf hu hw.symm h
  rcases min_le_iff.mp h with h|h
  · rw [← rotate M N A B H F G w u v]
    exact small_third hp hs hc hm ha hb hh hf hg hv hu.symm h
  exact small_third hp hs hc hm ha hb hf hg hh hw hv.symm h

end Products

end
end
end Complements
