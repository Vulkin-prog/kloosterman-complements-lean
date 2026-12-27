module

public import KloostermanComplements.SeriesPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial summation for an indexed multiset of products -/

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
variable {Y : Series ι} {u : ι} {P : ℕ → ℂ}

structure Uniform (Y : Series ι) (ξ C : ℝ) : Prop where
  positive : 0 ≤ C
  bound : ∀ w, ‖partialFourier Y ξ w‖ ≤ C

structure Variation (X D : ℝ) (P : ℕ → ℂ) : Prop where
  positive : 0 ≤ D
  last : ‖P (⌊4*X⌋₊+1)‖ ≤ D
  step : ∀ i ∈ sourceBand X, ‖P (i+1)-P i‖ ≤ D/X

theorem Source.at_end (hs : Source Y X A) (ξ : ℝ) :
    partialFourier Y ξ ⌊4*X⌋₊ = transformInput Y ξ :=
  sum_congr rfl fun _ h => ite_eq_left (mem_Ioc.mp (hs.supported _ h)).2

theorem Source.full (hs : Source Y X A) (h : Uniform Y ξ C) :
    ‖transformInput Y ξ‖ ≤ C := by
  rw [← hs.at_end]
  exact h.bound _

theorem telescope (hi : i ∈ sourceBand X) (P : ℕ → ℂ) :
    P i = P (⌊4*X⌋₊+1) - ∑ j ∈ sourceBand X, if i ≤ j then P (j+1)-P j else 0 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have he : (sourceBand X).filter (i ≤ ·) = Icc i ⌊4*X⌋₊ := by
    ext j
    rw [sourceBand,mem_filter,mem_Ioc,mem_Icc]
    omega
  rw [← sum_filter,he,sum_Icc_sub hu,sub_sub_cancel]

theorem Source.by_parts (hs : Source Y X A) (ξ : ℝ) (P : ℕ → ℂ) :
    weightedInput Y ξ P = transformInput Y ξ * P (⌊4*X⌋₊+1) -
      ∑ w ∈ sourceBand X, partialFourier Y ξ w * (P (w+1)-P w) := by
  simp only [transformInput,partialFourier,sum_mul]
  conv_rhs => arg 2; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [telescope (hs.supported i hi) P,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by simp only [mul_ite,ite_mul,mul_zero,zero_mul]

theorem Source.weighted (hs : Source Y X A) (h : Uniform Y ξ C) (hp : Variation X D P) :
    ‖weightedInput Y ξ P‖ ≤ 5*C*D := by
  have hx := zero_lt_one.trans_le hs.positive
  have hc := h.positive
  have hd := hp.positive
  have ht : ((sourceBand X).card:ℝ) ≤ 4*X := by
    rw [sourceBand,Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le (by positivity))
  rw [hs.by_parts]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  calc
    _ ≤ C*D + ∑ _ ∈ sourceBand X, C*(D/X) := by
      refine add_le_add (mul_le_mul (hs.full h) hp.last (norm_nonneg _) hc)
        ((norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_))
      rw [norm_mul]
      exact mul_le_mul (h.bound _) (hp.step _ hw) (norm_nonneg _) hc
    _ ≤ C*D + 4*X*(C*(D/X)) := by
      rw [sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = _ := by field_simp; ring

end FourierModel

end
end
end Complements
