module

public import KloostermanComplements.LogMean
public import KloostermanComplements.HarmonicGcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic sums over signed representatives of the cyclic increments -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks

variable {h k z : ZMod p}

theorem signed_injective (p : ℕ) [NeZero p] :
    Function.Injective (representative (p := p)) := by
  intro u v huv
  apply ZMod.val_injective
  have := u.val_lt
  have hv := v.val_lt
  unfold representative at huv
  split_ifs at huv <;> omega

theorem signed_half (s : Finset ℤ) (p : ℕ) (hl : ∀ i ∈ s, |i| ≤ (p:ℤ))
    (hs : (∀ i ∈ s, 0 ≤ i) ∨ ∀ i ∈ s, i < 0) :
    (∑ i ∈ s, |(i:ℝ)|⁻¹) ≤ harmonicMass p := by
  have hb : s.image Int.natAbs ⊆ insert 0 (Icc 1 p) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := abs_le.mp (hl i hi)
    rw [mem_insert,mem_Icc]
    omega
  have he : Set.InjOn Int.natAbs s := by
    intro i hi j hj hh
    rcases hs with hu|hu
    · have h₁ := hu i hi
      have h₂ := hu j hj
      omega
    have h₁ := hu i hi
    have h₂ := hu j hj
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹) hb
    (fun _ _ _ => by positivity)
  rw [sum_image he,sum_insert (by simp)] at ht
  simpa [harmonicMass] using ht

theorem signed_harmonic (p : ℕ) [NeZero p] :
    (∑ h : ZMod p, |liftStep h|⁻¹) ≤ 2*(1+log p) := by
  let s := univ.image (representative (p := p))
  have hl (i : ℤ) (hi : i ∈ s) : |i| ≤ (p:ℤ) := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    have he := lift_le z
    unfold liftStep at he
    exact_mod_cast he
  have he : (∑ h : ZMod p, |liftStep h|⁻¹) = ∑ i ∈ s, |(i:ℝ)|⁻¹ := by
    unfold s
    rw [sum_image (signed_injective p).injOn]
    rfl
  rw [he,← sum_filter_add_sum_filter_not s (fun i => 0 ≤ i)]
  refine le_trans (add_le_add (signed_half _ p (fun i hi => hl i (mem_filter.mp hi).1)
    (.inl fun _ hi => (mem_filter.mp hi).2)) (signed_half _ p
      (fun i hi => hl i (mem_filter.mp hi).1) (.inr fun _ hi => lt_of_not_ge (mem_filter.mp hi).2))) ?_
  linarith [harmonic_upper p]

def zeroCost (h : ZMod p) : ℝ := if h = 0 then 1 else 0

def logCost (K t : ℝ) (p : ℕ) : ℝ := (9+4*K)*4*p^2 / |t|

theorem log_cost_nn (hk : 0 ≤ K) (t : ℝ) (p : ℕ) : 0 ≤ logCost K t p := by
  unfold logCost
  positivity

theorem log_pair (hv : Interior A K V) (ht : 4* |t| *A^3 < p) (ht' : t ≠ 0)
    (h k : ZMod p) :
    ‖squareMean (twist t V) h k‖^2 ≤
      zeroCost h + zeroCost k + logCost K t p* |liftStep h|⁻¹* |liftStep k|⁻¹ := by
  have he := mean_unit_four (twist_unit hv.unit t) h k
  have hp := norm_nonneg (squareMean (twist t V) h k)
  have hc : 0 ≤ K := le_trans (sum_nonneg fun _ _ => norm_nonneg _) hv.variation
  have hp' : 0 ≤ logCost K t p* |liftStep h|⁻¹* |liftStep k|⁻¹ := by
    have := log_cost_nn hc t p
    positivity
  have hz (v : ZMod p) : 0 ≤ zeroCost v := by unfold zeroCost;split <;> norm_num
  rw [sq]
  refine (mul_le_of_le_one_left hp he).trans ?_
  by_cases hh : h = 0
  · have hs : zeroCost h = 1 := ite_eq_left hh
    linarith [hz k]
  by_cases hk : k = 0
  · have hs : zeroCost k = 1 := ite_eq_left hk
    linarith [hz h]
  refine (square_estimate hv ht ht' hh hk).trans ?_
  refine le_add_of_nonneg_of_le (add_nonneg (hz _) (hz _)) ?_
  unfold logCost
  exact le_of_eq (by ring)

end Mellin

end
end
end Complements
