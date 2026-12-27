module

public import KloostermanComplements.Envelope
public import KloostermanComplements.ConvolutionInsert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the powers of the unknown norm in both model contributions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Insertion

open Sampling.Cubes Spectrum Products Shifts Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {j : ℕ} {B F G H V W : ZMod p → ℂ}
  {M N S C L T Y R : ℝ} {a b : ℤ → ℂ} {i k : ℤ}

theorem gowers_insert (G F : ZMod p → ℂ) :
    ‖insertAt 3 G F‖ ≤ gowersNorm 3 G * gowersNorm 3 F ^ 7 := by
  refine (norm_mixedGowersMoment_le 2 (initial 3 G F)).trans_eq ?_
  let w : Fin 3 → Bool := fun _ => false
  rw [← mul_prod_erase _ _ (mem_univ w),show initial 3 G F w = G from if_pos rfl]
  refine congrArg (fun z => gowersNorm 3 G * z) ?_
  refine Eq.trans (prod_congr rfl fun ω hω => congrArg (gowersNorm 3)
    (show initial 3 G F ω = F from if_neg (mem_erase.mp hω).1)) ?_
  rw [prod_const,card_erase_of_mem (mem_univ _)]
  simp [Fintype.card_fun]

theorem absorption {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (he : x^8 ≤ t^8 + (y + t*x^7)) (hy : y^4 ≤ t^8 * x^24) :
    x ≤ 2*t := by
  have hh : y ≤ t^2*x^6 :=
    le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
      (hy.trans_eq (by ring))
  by_contra! h
  have hp : 0 < x := by linarith
  have h₁ := pow_le_pow_left₀ (by positivity) h.le 8
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le 2)
    (show 0 ≤ x^6 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h.le (show 0 ≤ x^7 by positivity)
  nlinarith only [h₁,h₂,h₃,he,hh,show 0 < x^8 by positivity]

theorem residual {A : ZMod p → ℝ} (ht : 0 ≤ T) (he : F = V-(B+G))
    (ha : Covers B A) (hv : ‖insertAt 3 V F‖ ≤ T^8)
    (hb : bill A * gowersNorm 2 F ^ 4 ≤ T^8) (hg : gowersNorm 3 G ≤ T) :
    gowersNorm 3 F ≤ 2*T := by
  have hn := gowersNorm_nonneg 2 F
  refine absorption ht hn (y := ‖insertAt 3 B F‖) ?_
    ((envelope_bound ha F).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hn 24)))
  refine (two_insertions F V (B+G) he).trans (add_le_add hv ?_)
  rw [insert_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((gowers_insert G F).trans
    (mul_le_mul_of_nonneg_right hg (pow_nonneg hn 7))))

theorem residual_convolution [Fact p.Prime] {A : ZMod p → ℝ}
    (hp : 5 ≤ p) (hm : 0 < M) (hn : 0 < N)
    (he : F = convolution p M N a b-(B+G)) (hf : UnitBound F)
    (hc : LastBound p M N a b L S) (hx : gowersNorm 2 F ≤ L)
    (ha : Covers B A) (ht : 0 ≤ T) (hs : M*N/p*S ≤ T^8)
    (hb : bill A * L^4 ≤ T^8) (hg : gowersNorm 3 G ≤ T) :
    gowersNorm 3 F ≤ 2*T := by
  refine residual ht he ha ((convolution_bound hp hm hn hc hf hx).trans hs) ?_ hg
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gowersNorm_nonneg 1 _) hx 4)
    (bill_nn A)).trans hb

end Insertion

end
end
end Complements
