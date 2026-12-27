module

public import KloostermanComplements.FromExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the character formula to the full and interval cubic estimates -/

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

variable {Ψ : ℝ → ℂ}

def unsplit (b : Coefficients R Q T ι) (Ψ : ℝ → ℂ) (X : ℝ) (z : ZMod p) :=
  b.model Ψ X (fun _ _ => window T) z.val

theorem raw_transfer (hc : Cutoff Ψ B) (hθ : 0 < θ) (he : 12*θ < tiny) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ} {F : ZMod p → ℂ}
      (w : Coefficients (index X) (X^(θ/2)) (height X) ι),
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^θ) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^θ) →
      F = convolution p U V a b-unsplit w Ψ X →
      (∀ ξ, ‖ft F ξ‖ ≤ X^(tiny-(1/600:ℝ)/2)) →
      (∀ z : ZMod p, ‖unsplit w Ψ X z‖ ≤ X^tiny) ∧ (∀ z, ‖F z‖ ≤ X^tiny) ∧
      gowersNorm 3 F ≤ X^(-gain) ∧ gowersNorm 3 F ≤ X^(-wanted) ∧
      ∀ z l, l ≤ p → gowersNorm 3 (fun x => Sampling.Arc.count z l x * F x) ≤
        Sampling.Arc.fee p * X^(-gain) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),scale_constant B hθ,
    expansion_transfer (ι := ι) hθ he]
    with X hx hB h p _ U V a b F w hl hu hUV hU hV ha hb hF hf
  have hp := zero_lt_one.trans_le hx
  let e := w.realize hc hp hl hu hB
  have hv : e.full = unsplit w Ψ X := w.realize_part hc hp hl hu hB _
  have hn : F = convolution p U V a b-e.full := by rw [hv,hF]
  rw [hn] at hf
  obtain ⟨hg,hi,hk⟩ := h e hl hu hUV hU hV ha hb hf
  rw [← hn] at hi hk
  rw [hv] at hg
  exact ⟨hg,hi,hk,hk.trans (Real.rpow_le_rpow_of_exponent_le hx
    (by unfold gain wanted;norm_num)),fun z _ hl => cyclic_cut z hl hk⟩

end Model

end
end
end Complements
