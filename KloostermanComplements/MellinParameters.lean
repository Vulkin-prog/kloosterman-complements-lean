module

public import KloostermanComplements.MellinBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The published scales and the stronger large-parameter estimate -/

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

omit [NeZero p] in
theorem paper_range (hx : 20 ≤ X) (hl : 4000*X ≤ p) (hu : (p:ℝ) ≤ 8000*X)
    (ha : 1 ≤ A) (hk : 0 ≤ K) (hA : A ≤ Q) (hK : K ≤ Q) :
    Range X p ⌊X^(1/600:ℝ)⌋₊ A K Q (X^(1/300:ℝ)) := by
  have hx' : 1 ≤ X := by linarith
  have hu' : 8000 ≤ X^3 := by
    exact le_trans (by norm_num : (8000:ℝ) ≤ 20^3) (pow_le_pow_left₀ (by norm_num) hx 3)
  exact ⟨by linarith,hu.trans ((mul_le_mul_of_nonneg_right hu' (by linarith :
    0 ≤ X)).trans_eq (by ring)),Nat.le_floor
      (by rw [Nat.cast_one];exact Real.one_le_rpow hx' (by norm_num)),(Nat.floor_le (by have := zero_lt_one.trans_le hx';positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)),
    Real.one_le_rpow hx' (by norm_num),Real.rpow_le_rpow_of_exponent_le hx' (by norm_num),
    ha,hk,hA,hK⟩

theorem lemma_thirteen_eventual {ε θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/100)
    (he : 12*θ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {A K Z : ℝ}
      {e : Expansion p ⌊X^(1/600:ℝ)⌋₊ A K (X^θ) (X^(1/300:ℝ)) ι} {s : ℕ → ι → Set ℝ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → A ≤ X^θ → K ≤ X^θ →
      1 ≤ Z → Z ≤ X^(1/300:ℝ) → Selection e (large Z) s →
      gowersNorm 3 (e.part s) ≤ X^ε * Z^(-(1/128):ℝ) ∧
      gowersNorm 3 (e.part s) ≤ X^ε * Z^(-(1/75264):ℝ) := by
  filter_upwards [eventually_ge_atTop (20:ℝ),eventual_high (ι := ι) hθ hθ' he]
    with X hx h p _ A K Z e s hl hu hA hK hz hZ hs
  have hk : 0 ≤ K := le_trans (sum_nonneg fun _ _ => norm_nonneg _) e.inner.variation
  have hw := h (paper_range hx hl hu e.inner.scale hk hA hK) hz hZ hs
  have hX : 0 < X := by linarith
  exact ⟨hw,hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hz (by norm_num)) (by positivity))⟩

end Mellin

end
end
end Complements
