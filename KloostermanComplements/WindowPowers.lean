module

public import KloostermanComplements.ModelWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power bookkeeping for rough and smooth insertions -/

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
  {X γ κ δ ε ζ η α β : ℝ}

open Filter

structure Powers (γ κ δ β ζ η ε α : ℝ) : Prop where
  positive : 0 < ε
  slope : 0 < δ
  length : 23176696*δ ≤ γ
  uniformity : 5948292*δ ≤ κ
  fourier : 4*κ + 4*ε ≤ β
  product : 10*ε + 8*α ≤ δ
  faces : 6*ζ + ε + 8*α ≤ 4*κ
  tail : α + ε ≤ η

theorem product_power (hx : 1 ≤ X) (hc : C * bilinearCost C ≤ X^ε)
    (ht : 10*ε + 8*α ≤ δ) :
    (X^ε)^9 * (C * bilinearCost C * X^(-δ)) ≤ (X^(-α))^8 := by
  have hp := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ X^(-δ))) (by positivity : 0 ≤ (X^ε)^9)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)

theorem low_power {A : ZMod p → ℝ} (hx : 1 ≤ X)
    (hb : bill A ≤ X^(6*ζ+ε)) (hi : 6*ζ + ε + 8*α ≤ 4*κ)
    (hu : gowersNorm 2 F ≤ X^(-κ)) :
    bill A * gowersNorm 2 F ^ 4 ≤ (X^(-α))^8 := by
  have hp := zero_lt_one.trans_le hx
  have hn := gowersNorm_nonneg 1 F
  refine (mul_le_mul hb (pow_le_pow_left₀ hn hu 4) (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)

theorem from_window [Fact p.Prime] {A : ZMod p → ℝ}
    (h : Powers γ κ δ β ζ η ε α) (hw : LastAt γ κ C δ X)
    (hp : 5 ≤ p) (h₁ : X ≤ C*p) (h₂ : (p:ℝ) ≤ C*X)
    (hx : M*N = X) (hm : X^γ ≤ M) (hn : X^γ ≤ N) (hx' : 1 ≤ X)
    (hc : C * bilinearCost C ≤ X^ε)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ X^ε) (hb : ∀ j ∈ dyad N, ‖b j‖ ≤ X^ε)
    (he : F = convolution p M N a b-(B+G))
    (hf : ∀ x, ‖F x‖ ≤ X^ε) (hg : ∀ ξ, ‖ft F ξ‖ ≤ X^(ε-β/2))
    (hv : Covers B A) (hl : bill A ≤ X^(6*ζ+ε))
    (ht : gowersNorm 3 G ≤ X^(ε-η)) :
    gowersNorm 3 F ≤ 2*X^(-α) := by
  have hX := zero_lt_one.trans_le hx'
  have hu := two_power hx' h.fourier hf hg
  refine residual (by positivity) he hv ?_ (low_power hx' hl h.faces hu) ?_
  · exact (bounded_convolution hw hp h₁ h₂ hx hm hn hX
      (Real.one_le_rpow hx' h.positive.le) ha hb hf hu).trans (product_power hx' hc h.product)
  exact ht.trans (Real.rpow_le_rpow_of_exponent_le hx' (by linarith [h.tail]))

theorem eventual_window (hc : 1 ≤ C) (h : Powers γ κ δ β ζ η ε α) {c : ℝ} (hs : c < α) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {M N : ℝ} {a b : ℤ → ℂ}
      {A : ZMod p → ℝ} {F B G : ZMod p → ℂ},
      5 ≤ p → X ≤ C*p → (p:ℝ) ≤ C*X → M*N = X → X^γ ≤ M → X^γ ≤ N →
      (∀ i ∈ dyad M, ‖a i‖ ≤ X^ε) → (∀ j ∈ dyad N, ‖b j‖ ≤ X^ε) →
      F = convolution p M N a b-(B+G) →
      (∀ x, ‖F x‖ ≤ X^ε) → (∀ ξ, ‖ft F ξ‖ ≤ X^(ε-β/2)) →
      Covers B A → bill A ≤ X^(6*ζ+ε) → gowersNorm 3 G ≤ X^(ε-η) →
      gowersNorm 3 F ≤ X^(-c) := by
  filter_upwards [eventual_last hc h.slope h.length h.uniformity,
    eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop h.positive).eventually (eventually_ge_atTop (C * bilinearCost C)),
    (tendsto_rpow_atTop (sub_pos.mpr hs)).eventually (eventually_ge_atTop (2:ℝ))]
    with X hw hx ho hh p _ M N a b A F B G hp h₁ h₂ he hm hn ha hb hF hf hg hv hl ht
  have hX := zero_lt_one.trans_le hx
  refine (from_window h hw hp h₁ h₂ he hm hn hx ho ha hb hF hf hg hv hl ht).trans ?_
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ X^(-α))).trans_eq
    (by rw [← Real.rpow_add hX,show α-c + -α = -c by ring])

theorem model_powers :
    Powers (1/5) (1/2500) (1/(2500*5948292)) (1/600)
      (1/10000) (1/(10000*75264)) (1/10^13) (82/10^13) := by
  constructor <;> norm_num

theorem model_window :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {M N : ℝ} {a b : ℤ → ℂ}
      {A : ZMod p → ℝ} {F B G : ZMod p → ℂ},
      5 ≤ p → X ≤ 8000*p → (p:ℝ) ≤ 8000*X → M*N = X → X^(1/5:ℝ) ≤ M → X^(1/5:ℝ) ≤ N →
      (∀ i ∈ dyad M, ‖a i‖ ≤ X^(1/10^13:ℝ)) → (∀ j ∈ dyad N, ‖b j‖ ≤ X^(1/10^13:ℝ)) →
      F = convolution p M N a b-(B+G) →
      (∀ x, ‖F x‖ ≤ X^(1/10^13:ℝ)) → (∀ ξ, ‖ft F ξ‖ ≤ X^((1/10^13:ℝ)-(1/600:ℝ)/2)) →
      Covers B A → bill A ≤ X^(6*(1/10000:ℝ)+(1/10^13:ℝ)) → gowersNorm 3 G ≤ X^((1/10^13:ℝ)-(1/(10000*75264):ℝ)) →
      gowersNorm 3 F ≤ X^(-(8/10^12:ℝ)) :=
  eventual_window (by norm_num : (1:ℝ) ≤ 8000) model_powers
    (by norm_num : (8:ℝ)/10^12 < 82/10^13)

end Insertion

end
end
end Complements
