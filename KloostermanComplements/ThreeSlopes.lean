module

public import KloostermanComplements.RotateSlopes
public import KloostermanComplements.PowerInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.3 and a stronger saving for three distinct slopes -/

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

open Filter

variable {γ c δ X : ℝ}

def bilinearCost (C : ℝ) : ℝ := 4 * (1 + fourthCost C)

theorem bilinearCost_pos (C : ℝ) : 0 < bilinearCost C := by
  have := fourthCost_pos C
  unfold bilinearCost
  positivity

theorem finite_bilinear [Fact p.Prime] (hp : Modulus p M N C S)
    (hs : 10^10 ≤ S) (hc : 10*C ≤ S) (hm : S^5794174 ≤ M)
    (ha : ∀ i ∈ dyad M, ‖A i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖B j‖ ≤ 1)
    (hf : UnitBound F) (hg : UnitBound G) (hh : UnitBound H)
    (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u)
    (hq : min (gowersNorm 2 F) (min (gowersNorm 2 G) (gowersNorm 2 H)) ≤ 1/S^1487073)
    {Y : ℝ} (hy : 0 < Y) (he : Y^4 = S) :
    ‖bilinear M N A B F G H u v w‖ ≤ bilinearCost C / Y := by
  have ht := small_any hp hs hc hm ha hb hf hg hh hu hv hw hq
  have hl := fourthCost_pos C
  have hn : 1 ≤ 1+fourthCost C := by linarith
  have hp' : 1 ≤ M := by linarith [hp.hm]
  refine (compare_averages hp' (hp'.trans hp.mn) _ _ _ _ _ _ _ _).trans ?_
  rw [bilinearCost, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (by positivity) ?_) (by norm_num)
  rw [div_pow,he]
  refine ht.trans (div_le_div_of_nonneg_right ?_ hp.scale.pos.le)
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_self_pow₀ hn (by decide))

def ThreeSlopeBound (γ c C δ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {M N : ℝ} {p : ℕ} [Fact p.Prime] {u v w : ZMod p}
    {A B : ℤ → ℂ} {F G H : ZMod p → ℂ},
    M*N = X → X^γ ≤ M → M ≤ N → X ≤ C*p → (p:ℝ) ≤ C*X →
    u ≠ v → v ≠ w → w ≠ u →
    (∀ i ∈ dyad M, ‖A i‖ ≤ 1) → (∀ j ∈ dyad N, ‖B j‖ ≤ 1) →
    UnitBound F → UnitBound G → UnitBound H →
    min (gowersNorm 2 F) (min (gowersNorm 2 G) (gowersNorm 2 H)) ≤ X^(-c) →
    ‖bilinear M N A B F G H u v w‖ ≤ bilinearCost C * X^(-δ)

theorem three_slopes (hc : 1 ≤ C) (hd : 0 < δ)
    (hg : 23176696*δ ≤ γ) (hu : 5948292*δ ≤ c) :
    ThreeSlopeBound γ c C δ := by
  have hd' : 0 < 4*δ := by linarith
  have hγ : 0 < γ := by linarith
  filter_upwards [eventual_scale hd',
    (tendsto_rpow_atTop hd').eventually (eventually_ge_atTop ((10:ℝ)^10)),
    (tendsto_rpow_atTop hd').eventually (eventually_ge_atTop (10*C)),
    (tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (2:ℝ))]
    with X hs hh hl hX M N p _ u v w A B F G H he hm hn h₁ h₂ huv hvw hwu ha hb hf hG hH hq
  have hx := hs.xpos
  have hp : Modulus p M N C (X^(4*δ)) := by
    refine ⟨hX.trans hm,hn,hc,?_,?_,?_⟩
    · rwa [he]
    · rw [mul_assoc,he];exact h₂
    · rwa [he]
  have hM : (X^(4*δ))^5794174 ≤ M := by
    rw [← Real.rpow_mul_natCast hx.le]
    exact (Real.rpow_le_rpow_of_exponent_le hs.xone (by norm_num;linarith)).trans hm
  have hu' : X^(-c) ≤ 1/(X^(4*δ))^1487073 := by
    rw [← Real.rpow_mul_natCast hx.le,one_div,← Real.rpow_neg hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hs.xone (by norm_num;linarith)
  rw [Real.rpow_neg hx.le,← div_eq_mul_inv]
  refine finite_bilinear hp hh hl hM ha hb hf hG hH huv hvw hwu (hq.trans hu')
    (Real.rpow_pos_of_pos hx δ) ?_
  rw [← Real.rpow_mul_natCast hx.le,show δ*((4:ℕ):ℝ) = 4*δ by norm_num;ring]

theorem strong_bilinear (hC : 1 ≤ C) (hc : 0 < c) (hg : 4*c ≤ γ) :
    ThreeSlopeBound γ c C (c/5948292) :=
  three_slopes hC (by positivity) (by linarith) (by linarith)

theorem theorem_1_3 (hC : 1 ≤ C) (hc : 0 < c) (hg : c ≤ γ/8) :
    ThreeSlopeBound γ c C (c/2000000/8) :=
  three_slopes hC (by positivity) (by linarith) (by linarith)

end Products

end
end
end Complements
