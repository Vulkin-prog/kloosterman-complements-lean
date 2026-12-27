module

public import KloostermanComplements.ModelTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separate central and distant rational frequencies with no overlap loss -/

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

variable (b₁ : Parameters X T B C (𝓕 w₀) Ψ) (hs : Source Y X A)
include b₁ hs

theorem Parameters.major_sum (hw : WindowTest w₀) (hr : 0 < R)
    (ht : (R:ℝ)^2 ≤ T) (hR : (R:ℝ)/X ≤ arcRadius R) (hξ : ¬Minor X R ξ) :
    ‖transformInput Y ξ - ∑ s ∈ closeSet R ξ, responseAt (𝓕 w₀) Ψ X T Y ξ s‖ ≤
      A*X*(52*B*C/R) := by
  obtain ⟨s,hf,he⟩ := major_point hξ
  have hm : s ∈ closeSet R ξ := mem_filter.mpr ⟨hf,he.mono hR⟩
  rw [sum_eq_single_of_mem s hm fun v hv hne =>
    (hne (card_le_one.mp (close_card R ξ) v hv s hm)).elim]
  have := b₁.bpos
  have := b₁.cpos
  unfold responseAt
  exact hs.comparison (P := response (𝓕 w₀) Ψ X T (ξ-rationalPoint s)) ξ (by positivity) fun _ hi => central_near b₁ hw hr ht he hi

theorem Parameters.minor_sum (R : ℕ) (hm : Uniform Y ξ L) :
    ‖transformInput Y ξ - ∑ s ∈ closeSet R ξ, responseAt (𝓕 w₀) Ψ X T Y ξ s‖ ≤
      L + 120*L*B*C := by
  refine (norm_sub_le ..).trans (add_le_add (hs.full hm) ?_)
  refine (norm_sum_le_of_le _ (n := fun _ => 5*L*(24*B*C))
    fun s _ => hs.weighted hm (b₁.variation _)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have := b₁.bpos
  have := b₁.cpos
  have := hm.positive
  exact (mul_le_mul_of_nonneg_right (show ((closeSet R ξ).card:ℝ) ≤ 1 by
    exact_mod_cast close_card R ξ) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 420000 in
theorem Parameters.distant_sum (hr : 0 < R) (ξ : ℝ) :
    ‖∑ s ∈ (fractions R).filter (fun s => ¬Near (ξ-rationalPoint s) (arcRadius R)),
        responseAt (𝓕 w₀) Ψ X T Y ξ s‖ ≤
      (R:ℝ)^2 * (A*X*(90*B*C*T^2/X * (R:ℝ)^2)) := by
  have := b₁.bpos
  have := b₁.cpos
  have := b₁.xpos
  have := hs.bounded
  refine (norm_sum_le_of_le _ (n := fun _ => A*X*(90*B*C*T^2/X * (R:ℝ)^2))
    fun s h => hs.estimate (P := response (𝓕 w₀) Ψ X T (ξ-rationalPoint s)) ξ (by positivity)
      fun _ hi => b₁.distant (θ := ξ-rationalPoint s) hr (mem_filter.mp h).2 hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans
    (fractions_size R)) (by positivity)

end FourierModel

end
end
end Complements
