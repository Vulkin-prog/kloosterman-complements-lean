module

public import KloostermanComplements.ResponseRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier transform of the hybrid model as a sum over reduced fractions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

variable {Y : Series ι} {ν : ι} {P : ℕ → ℂ}

variable {s v₀ : RationalPoint}

def modelTransform (p R : ℕ) (X T : ℝ) (W Ψ : ℝ → ℂ) (Y : Series ι) (ξ : ℝ) :=
  ∑ n ∈ range p, smooth Y R X T W Ψ n * additive (-ξ*n)

def responseAt (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T : ℝ) (Y : Series ι) (ξ : ℝ)
    (s : RationalPoint) :=
  weightedInput Y ξ (response g Ψ X T (ξ-rationalPoint s))

omit [NeZero p] in
theorem model_dft (b₁ : Parameters X T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hp : 4000*X ≤ p) (R : ℕ) (Y : Series ι) (ξ : ℝ) :
    modelTransform p R X T w₀ Ψ Y ξ =
      ∑ s ∈ fractions R, responseAt (𝓕 w₀) Ψ X T Y ξ s := by
  simp only [modelTransform,smooth,kernel_in_fractions,responseAt,weightedInput,
    response_eq_range b₁ hp,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun n _ =>
    atom_phase hw b₁.tpos X ξ (rationalPoint s) Ψ (Y.amount i) n (Y.place i)

theorem Source.estimate (hs : Source Y X A) (ξ : ℝ) (hd : 0 ≤ D)
    (hu : ∀ i ∈ sourceBand X, ‖P i‖ ≤ D) :
    ‖weightedInput Y ξ P‖ ≤ A*X*D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.total hd)
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_mul,norm_mul,additive_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (hu _ (hs.supported i hi)) (norm_nonneg _)

theorem Source.comparison (hs : Source Y X A) (ξ : ℝ) (hd : 0 ≤ D)
    (hu : ∀ i ∈ sourceBand X, ‖P i-1‖ ≤ D) :
    ‖transformInput Y ξ - weightedInput Y ξ P‖ ≤ A*X*D := by
  rw [norm_sub_rev]
  have he : weightedInput Y ξ P - transformInput Y ξ =
      weightedInput Y ξ (fun i => P i-1) := by
    rw [weightedInput,transformInput,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sub,mul_one]
  rw [he]
  exact hs.estimate ξ hd hu

def closeSet (R : ℕ) (ξ : ℝ) :=
  (fractions R).filter fun s => Near (ξ-rationalPoint s) (arcRadius R)

theorem close_card (R : ℕ) (ξ : ℝ) : (closeSet R ξ).card ≤ 1 := by
  rw [card_le_one]
  intro s hs v hv
  obtain ⟨hl,he⟩ := mem_filter.mp hs
  obtain ⟨hr,hf⟩ := mem_filter.mp hv
  exact single_central hl hr he hf

end FourierModel

end
end
end Complements
