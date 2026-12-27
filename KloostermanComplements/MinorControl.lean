module

public import KloostermanComplements.SummationWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform estimate for the actual convolution with any moving product cutoff -/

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
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
variable {Y : Series ι} {u : ι} {P : ℕ → ℂ}

structure Data (p R : ℕ) (X U V B : ℝ) (a b : ℤ → ℂ) : Prop where
  positive : 0 < R
  product : U*V = X
  left : (R:ℝ) ≤ U
  right : (R:ℝ) ≤ V
  large : 4000*X ≤ p
  bounded : 0 ≤ B
  first : ∀ i ∈ dyad U, ‖a i‖ ≤ B
  second : ∀ j ∈ dyad V, ‖b j‖ ≤ B

variable (h : Data p R X U V B a b)

include h

omit [NeZero p] in
theorem Data.one_left : 1 ≤ U :=
  (show 1 ≤ (R:ℝ) by exact_mod_cast h.positive).trans h.left

omit [NeZero p] in
theorem Data.one_right : 1 ≤ V :=
  (show 1 ≤ (R:ℝ) by exact_mod_cast h.positive).trans h.right

omit [NeZero p] in
theorem Data.one : 1 ≤ X :=
  (one_le_mul_of_one_le_of_one_le h.one_left h.one_right).trans_eq h.product

omit [NeZero p] in
theorem Data.source : Source (input U V a b) X (4*B^2) := by
  rw [← h.product]
  exact input_source h.one_left h.one_right h.bounded h.first h.second

omit [NeZero p] in
theorem Data.minor_room : 2*U < p ∧ 2*V < p := by
  have hp := h.large
  have hu := le_mul_of_one_le_right (zero_le_one.trans h.one_left) h.one_right
  have hv := le_mul_of_one_le_left (zero_le_one.trans h.one_right) h.one_left
  constructor <;> linarith [h.one,h.product]

theorem Data.minor (hξ : Minor X R ξ) :
    Uniform (input U V a b) ξ (truncationCost p R X B B) := by
  have hB := h.bounded
  have hu := zero_le_one.trans h.one_left
  have hv := zero_le_one.trans h.one_right
  obtain ⟨hl,hr⟩ := h.minor_room
  constructor
  · have hf : 1 ≤ Sampling.Arc.fee p := by
      have ht := Real.log_nonneg (by exact_mod_cast NeZero.pos p : 1 ≤ (p:ℝ))
      unfold Sampling.Arc.fee
      linarith
    have := h.one
    unfold truncationCost
    positivity
  intro w
  rw [← h.product] at hξ ⊢
  rw [partial_input hu hv]
  exact hξ.neg.partial_bound h.positive h.left h.right hB hB
    (fun _ hi => h.first _ ((nat_dyad hu).mpr hi))
    (fun _ hj => h.second _ ((nat_dyad hv).mpr hj)) hl hr w

theorem Data.weighted_minor (hξ : Minor X R ξ) (hp : Variation X D P) :
    ‖weightedInput (input U V a b) ξ P‖ ≤ 5*truncationCost p R X B B*D :=
  h.source.weighted (h.minor hξ) hp

end FourierModel

end
end
end Complements
