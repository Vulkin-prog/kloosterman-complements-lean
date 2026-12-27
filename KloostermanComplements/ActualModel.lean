module

public import KloostermanComplements.ModelMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The standard smoothed model and the single remaining Fourier estimate -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Model

open Sampling.Cubes Spectrum Products Insertion Amplification Mellin Filter
open scoped BigOperators ComplexConjugate

variable {p R : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*}
open Plane MeasureTheory
variable {q d l r i j g k w z : ℕ} {f : Frequency} {s : Band}
  {W Ψ : ℝ → ℂ} {t u v : ℝ}
variable {H : ℝ}

def standard (X U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  smooth (input U V a b) (index X) X (height X) W Ψ

def standardCycle (p : ℕ) (X U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) (z : ZMod p) :=
  standard X U V a b W Ψ z.val

theorem standard_formula (hw : Continuous W) (hH : ∀ t, ‖W t‖ ≤ H)
    (hc : Cutoff Ψ B) (hθ : 0 < θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {U V : ℝ} {a b : ℤ → ℂ},
      X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      ∃ c : Coefficients (index X) (X^(θ/2)) (height X) Band,
        (∀ z, standard X U V a b W Ψ z = c.model Ψ X (fun _ _ => Mellin.window (height X)) z) ∧
        ∀ s : ℕ → Band → Set ℝ,
          (∀ l ∈ Icc 1 (index X), ∀ i ∈ c.indices l, s l i ⊆ Mellin.window (height X)) →
            ∀ z, ‖c.model Ψ X s z‖ ≤ X^θ := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventual_mass hθ hw hH,
    Sampling.absorb B 1 (show 0 < θ/2 by positivity)] with X hx h hB U V a b hu hv ha hb
  have hp : 0 < X := by linarith
  have he := h hu hv ha hb
  refine ⟨build hw he,smooth_model hw he Ψ X,?_⟩
  intro s hs z
  refine (arbitrary_maximum hx hc _ (by positivity) hs z).trans ?_
  rw [pow_one] at hB
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ X^(θ/2))).trans_eq ?_
  rw [← Real.rpow_add hp,add_halves]

theorem standard_maximum (hw : Continuous W) (hH : ∀ t, ‖W t‖ ≤ H)
    (hc : Cutoff Ψ B) (hθ : 0 < θ) :
    ∀ᶠ X : ℝ in atTop, ∀ {U V : ℝ} {a b : ℤ → ℂ},
      X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      ∀ z, ‖standard X U V a b W Ψ z‖ ≤ X^θ := by
  filter_upwards [standard_formula hw hH hc hθ] with X h U V a b hu hv ha hb z
  obtain ⟨c,he,hc⟩ := h hu hv ha hb
  rw [he z]
  exact hc _ (fun _ _ _ _ => Set.Subset.rfl) z

theorem reduce_to_fourier (hw : Continuous W) (hH : ∀ t, ‖W t‖ ≤ H)
    (hc : Cutoff Ψ B) (hθ : 0 < θ) (he : 12*θ < tiny) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ} {F : ZMod p → ℂ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      F = convolution p U V a b - standardCycle p X U V a b W Ψ →
      (∀ ξ, ‖ft F ξ‖ ≤ X^(tiny-(1/600:ℝ)/2)) →
      (∀ z : ZMod p, ‖standardCycle p X U V a b W Ψ z‖ ≤ X^tiny) ∧ (∀ z, ‖F z‖ ≤ X^tiny) ∧
      gowersNorm 3 F ≤ X^(-gain) ∧ gowersNorm 3 F ≤ X^(-wanted) ∧
      ∀ z l, l ≤ p → gowersNorm 3 (fun x => Sampling.Arc.count z l x * F x) ≤
        Sampling.Arc.fee p * X^(-gain) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),standard_formula hw hH hc hθ,
    raw_transfer (ι := Band) hc hθ he]
    with X hx h h' p _ U V a b F hl hu hUV hU hV ha hb hF hf
  obtain ⟨c,heq,_⟩ := h hU hV ha hb
  have hg : standardCycle p X U V a b W Ψ = unsplit c Ψ X := funext fun _ => heq _
  rw [hg] at hF ⊢
  have ht := Real.rpow_le_rpow_of_exponent_le hx (show θ/8 ≤ θ by linarith)
  exact h' c hl hu hUV hU hV (fun i hi => (ha i hi).trans ht)
    (fun i hi => (hb i hi).trans ht) hF hf

end Model

end
end
end Complements
