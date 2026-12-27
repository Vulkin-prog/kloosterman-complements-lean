module

public import KloostermanComplements.RescaleOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A symmetric window for the convolution at the free vertex -/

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

def LastAt (γ κ C δ X : ℝ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M N : ℝ} {a b : ℤ → ℂ},
    M*N = X → X^γ ≤ M → M ≤ N → X ≤ C*p → (p:ℝ) ≤ C*X →
    (∀ i ∈ dyad M, ‖a i‖ ≤ 1) → (∀ j ∈ dyad N, ‖b j‖ ≤ 1) →
    LastBound p M N a b (X^(-κ)) (bilinearCost C * X^(-δ))

theorem eventual_last (hc : 1 ≤ C) (hd : 0 < δ)
    (hg : 23176696*δ ≤ γ) (hu : 5948292*δ ≤ κ) :
    ∀ᶠ X : ℝ in atTop, LastAt γ κ C δ X := by
  have ht := three_slopes hc hd hg hu
  unfold ThreeSlopeBound at ht
  filter_upwards [ht] with X h p _ M N a b hx hm hn h₁ h₂ ha hb u v w F G H
    huv hvw hwu hf hG hh hH
  exact h hx hm hn h₁ h₂ huv hvw hwu ha hb hf hG hh
    ((min_le_right _ _).trans ((min_le_right _ _).trans hH))

theorem ordered_convolution [Fact p.Prime]
    (hw : LastAt γ κ C δ X) (hp : 5 ≤ p) (h₁ : X ≤ C*p) (h₂ : (p:ℝ) ≤ C*X)
    (hx : M*N = X) (hm : X^γ ≤ M) (hn : M ≤ N) (hx' : 0 < X)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖b j‖ ≤ 1)
    (hf : UnitBound F) (hu : gowersNorm 2 F ≤ X^(-κ)) :
    ‖insertAt 3 (convolution p M N a b) F‖ ≤ (C * bilinearCost C) * X^(-δ) := by
  have hM := (Real.rpow_pos_of_pos hx' γ).trans_le hm
  refine (convolution_bound hp hM (hM.trans_le hn) (hw hx hm hn h₁ h₂ ha hb) hf hu).trans ?_
  have hC := bilinearCost_pos C
  rw [hx,mul_assoc C]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr h₁)
    (by positivity)

theorem bounded_convolution [Fact p.Prime]
    (hw : LastAt γ κ C δ X) (hp : 5 ≤ p) (h₁ : X ≤ C*p) (h₂ : (p:ℝ) ≤ C*X)
    (hx : M*N = X) (hm : X^γ ≤ M) (hn : X^γ ≤ N) (hx' : 0 < X) (hl : 1 ≤ L)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ L) (hb : ∀ j ∈ dyad N, ‖b j‖ ≤ L)
    (hf : ∀ x, ‖F x‖ ≤ L) (hu : gowersNorm 2 F ≤ X^(-κ)) :
    ‖insertAt 3 (convolution p M N a b) F‖ ≤ L^9 * ((C * bilinearCost C) * X^(-δ)) := by
  have hp' := zero_lt_one.trans_le hl
  have hA := fun i hi => attenuate_unit hp' (ha i hi)
  have hB := fun i hi => attenuate_unit hp' (hb i hi)
  have hF : UnitBound (attenuate L F) := fun x => attenuate_unit hp' (hf x)
  have hU := (attenuate_two hl F).trans hu
  rw [rescale_origin hp']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total M N with h|h
  · exact ordered_convolution hw hp h₁ h₂ hx hm h hx' hA hB hF hU
  rw [convolution_comm]
  exact ordered_convolution hw hp h₁ h₂ ((mul_comm N M).trans hx) hn h hx' hB hA hF hU

theorem two_power (hx : 1 ≤ X) (hk : 4*κ + 4*ε ≤ β)
    (hf : ∀ x, ‖F x‖ ≤ X^ε) (hg : ∀ ξ, ‖ft F ξ‖ ≤ X^(ε-β/2)) :
    gowersNorm 2 F ≤ X^(-κ) := by
  have hp := zero_lt_one.trans_le hx
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    ((fourier_two F hf hg).trans ?_)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)

end Insertion

end
end
end Complements
