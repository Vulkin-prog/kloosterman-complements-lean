module

public import KloostermanComplements.ConvolutionModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 10 with only the Mellin mass and Fourier approximation as inputs -/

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

def tiny : ℝ := 1/10^13

def gain : ℝ := 8/10^12

def wanted : ℝ := 3/10^12

theorem expansion_transfer (hθ : 0 < θ) (he : 12*θ < tiny) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ}
      (e : Expansion p (index X) 16000 8000 (X^θ) (height X) ι),
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^θ) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^θ) →
      (∀ ξ, ‖ft (convolution p U V a b-e.full) ξ‖ ≤ X^(tiny-(1/600:ℝ)/2)) →
      (∀ z, ‖e.full z‖ ≤ X^tiny) ∧
      (∀ z, ‖(convolution p U V a b-e.full) z‖ ≤ X^tiny) ∧
      gowersNorm 3 (convolution p U V a b-e.full) ≤ X^(-gain) := by
  have hh : θ ≤ 1/100 := by unfold tiny at he;linarith
  filter_upwards [eventually_ge_atTop (20:ℝ),eventual_budget hθ hh,
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 16000),
    eventual_mellin_cost hθ he,eventual_split (ι := ι) hθ hh he,model_window]
    with X hx hB hQ hc hs hw p _ U V a b e hl hu hUV hU hV ha hb hf
  have hx' : 1 ≤ X := by linarith
  have hp : 5 ≤ p := by exact_mod_cast (show (5:ℝ) ≤ p by linarith)
  have hX := zero_lt_one.trans_le hx'
  have hu' := lt_of_lt_of_le (by positivity) hU
  have hv' := lt_of_lt_of_le (by positivity) hV
  have h : Range X p (index X) 16000 8000 (X^θ) (height X) :=
    paper_range hx hl hu (by norm_num) (by norm_num) hQ (by linarith)
  have hi (z : ZMod p) : ‖(convolution p U V a b-e.full) z‖ ≤ X^tiny :=
    (difference_le hu' hv' (by rw [hUV];linarith) (hB h).1 ha hb z).trans hc.1
  obtain ⟨hg,B,G,D,hd,hd',hd'',hg'⟩ := hs e h (cut_range hx').1 (cut_range hx').2
  have he' := Real.rpow_le_rpow_of_exponent_le hx' (by linarith : θ ≤ tiny)
  refine ⟨hg,hi,hw (A := D) (B := B) (G := G) hp (by linarith) hu hUV hU hV
    (fun i h => (ha i h).trans he') (fun j h => (hb j h).trans he')
    (by rw [hd]) hi hf hd' ?_ ?_⟩
  · exact hd''.trans (low_power hx' tiny)
  exact hg'.trans (high_power hx' tiny)

end Model

end
end
end Complements
