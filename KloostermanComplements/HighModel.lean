module

public import KloostermanComplements.MellinData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 13.1 on the paper scales, with a larger admissible exponent -/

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

open MeasureTheory

variable {ι : Type*}

variable {Ψ : ℝ → ℂ}

theorem scale_constant (B : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℝ in atTop, B*X^(θ/2) ≤ X^θ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop B)] with X hx hB
  exact (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ X^(θ/2))).trans_eq
    (by rw [← Real.rpow_add hx,add_halves])

theorem cutoff_high (hc : Cutoff Ψ B) (hθ : 0 < θ) (hθ' : θ ≤ 1/100)
    (he : 12*θ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {Z : ℝ}
      (b : Coefficients ⌊X^(1/600:ℝ)⌋₊ (X^(θ/2)) (X^(1/300:ℝ)) ι)
      {s : ℕ → ι → Set ℝ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → 1 ≤ Z → Z ≤ X^(1/300:ℝ) →
      Restriction b (large Z) s →
      gowersNorm 3 (fun z : ZMod p => b.model Ψ X s z.val) ≤ X^ε * Z^(-(1/128):ℝ) ∧
      gowersNorm 3 (fun z : ZMod p => b.model Ψ X s z.val) ≤ X^ε * Z^(-(1/75264):ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),scale_constant B hθ,
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 16000),
    lemma_thirteen_eventual (ι := ι) hθ hθ' he] with X hx hb hm ht p _ Z b s hl hu hz hZ hs
  rw [← b.realize_part hc hx hl hu hb s]
  exact ht hl hu hm (by linarith) hz hZ ⟨hs.measurable,hs.subset,hs.condition⟩

/-- Both exponents hold for every measurable selection of the large parameters.
The arithmetic conditions concern only the original conductors and the mass per divisor. -/
theorem smooth_high (ι : Type*) (hc : HasCompactSupport Ψ) (hd : ContDiff ℝ 1 Ψ)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Set.Icc (1/2:ℝ) 5) (he : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {Z : ℝ}
      (b : Coefficients ⌊X^(1/600:ℝ)⌋₊ (X^θ) (X^(1/300:ℝ)) ι)
      {s : ℕ → ι → Set ℝ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → 1 ≤ Z → Z ≤ X^(1/300:ℝ) →
      Restriction b (large Z) s →
      gowersNorm 3 (fun z : ZMod p => b.model Ψ X s z.val) ≤ X^ε * Z^(-(1/128):ℝ) ∧
      gowersNorm 3 (fun z : ZMod p => b.model Ψ X s z.val) ≤ X^ε * Z^(-(1/75264):ℝ) := by
  obtain ⟨B,hB⟩ := cutoff_exists hc hd hs
  let δ := min (ε/24) (1/100)
  have hδ : 0 < δ := by unfold δ;positivity
  exact ⟨δ/2,half_pos hδ,cutoff_high hB hδ (min_le_right _ _)
    (by have hu : δ ≤ ε/24 := min_le_left _ _;linarith)⟩

end Mellin

end
end
end Complements
