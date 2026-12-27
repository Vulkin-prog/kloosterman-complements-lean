module

public import KloostermanComplements.MellinScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The high and low estimates with an arbitrarily small subpower loss -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

open Filter

variable {X S ε θ : ℝ}

variable {ι : Type*}

theorem eventual_mellin_cost (hθ : 0 < θ) (he : 12*θ < ε) :
    ∀ᶠ X : ℝ in atTop, 2*(X^θ)^3 ≤ X^ε ∧
      4608*(X^θ)^12 ≤ X^ε ∧ (X^θ)^2 ≤ X^ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop 4608)]
    with X hx h
  have hp := zero_lt_one.trans_le hx
  have hq := Real.one_le_rpow hx hθ.le
  have hd : 4608*(X^θ)^12 ≤ X^ε := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (X^θ)^12)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      show ε-12*θ+θ*↑(12:ℕ) = ε by norm_num;ring]
  exact ⟨le_trans (mul_le_mul (by norm_num : (2:ℝ) ≤ 4608)
    (pow_le_pow_right₀ hq (by decide : (3:ℕ) ≤ 12)) (by positivity) (by norm_num)) hd,hd,
    (pow_le_pow_right₀ hq (by decide : (2:ℕ) ≤ 12)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4608)).trans hd)⟩

theorem eventual_high (hθ : 0 < θ) (hθ' : θ ≤ 1/100) (he : 12*θ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {R : ℕ} {A K T Z : ℝ}
      {e : Expansion p R A K (X^θ) T ι} {s : ℕ → ι → Set ℝ},
      Range X p R A K (X^θ) T → 1 ≤ Z → Z ≤ T → Selection e (large Z) s →
      gowersNorm 3 (e.part s) ≤ X^ε * Z^(-(1/128):ℝ) := by
  filter_upwards [eventual_budget hθ hθ', eventual_mellin_cost hθ he]
    with X hb hc p _ R A K T Z e s hx hz hZ hs
  have hz' := zero_lt_one.trans_le hz
  exact (high_measurable (hb hx).1 hz hZ hs).trans
    (mul_le_mul_of_nonneg_right hc.1 (by positivity))

theorem eventual_split (hθ : 0 < θ) (hθ' : θ ≤ 1/100) (he : 12*θ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {R : ℕ} {A K T Z : ℝ}
      (e : Expansion p R A K (X^θ) T ι),
      Range X p R A K (X^θ) T → 1 ≤ Z → Z ≤ T →
      (∀ z, ‖e.full z‖ ≤ X^ε) ∧
      ∃ (B G : ZMod p → ℂ) (D : ZMod p → ℝ), e.full = B+G ∧ Covers B D ∧
        bill D ≤ X^ε*Z^3 ∧ gowersNorm 3 G ≤ X^ε * Z^(-(1/128):ℝ) := by
  filter_upwards [eventual_budget hθ hθ',eventual_mellin_cost hθ he,
    eventual_high (ι := ι) hθ hθ' he] with X hb hc hh p _ R A K T Z e hx hz hZ
  obtain ⟨b,hr,hu⟩ := hb hx
  have hq := zero_lt_one.trans_le b.norm
  have hz' := zero_lt_one.trans_le hz
  have hp : (18*Z*X^θ)*(R:ℝ)^12 ≤ p := by
    refine le_trans ?_ hu
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by norm_num)) hq.le)
      (by positivity)
  exact ⟨fun z => (e.full_bound b z).trans hc.2.2,_,_,_,low_high e Z,
    low_covered b hz hr (select_low e Z),(low_bill b hz hr hp).trans
      (mul_le_mul_of_nonneg_right hc.2.1 (by positivity)),hh hx hz hZ (select_high e Z)⟩

end Mellin

end
end
end Complements
