module

public import KloostermanComplements.RowMeasures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reducing two independent averages to deterministic choices of frequencies -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {ι κ τ : Type*} {M Z b : ℝ} {a x y : ℤ} {α ξ ζ : ℝ}
variable {X : Law ι M Z b} {Y : Law κ M Z b} {W : ℤ → ℤ → ℝ → ℝ → ℝ}

def inWindow (M Z b : ℝ) (g : ℤ → ℝ) :=
  ∀ i ∈ dyad M, Near (i*g i-b) (Z/M)

def pairMean (X : Law ι M Z b) (Y : Law κ M Z b) (W : ℤ → ℤ → ℝ → ℝ → ℝ) :=
  ∑ x ∈ dyad M, X.mean x fun ξ => ∑ y ∈ dyad M, Y.mean y (W x y ξ)

theorem Law.finite_sum (Y : Law κ M Z b) (hy : y ∈ dyad M) (g : ℤ → ℝ)
    (hu : ∀ i j x t, 0 ≤ W i j x t ∧ W i j x t ≤ 1) :
    (∑ i ∈ dyad M, Y.mean y (W i y (g i))) =
      Y.mean y fun t => ∑ i ∈ dyad M, W i y (g i) t := by
  unfold Law.mean
  simp only [mul_sum]
  exact (Summable.tsum_finsetSum (f := fun i k => Y.wt y k * W i y (g i) (Y.arg y k))
    (fun i _ => Y.summable hy (hu i y (g i)))).symm

theorem pair_mean_nonneg (X : Law ι M Z b) (Y : Law κ M Z b)
    (hu : ∀ i j x t, 0 ≤ W i j x t ∧ W i j x t ≤ 1) :
    0 ≤ pairMean X Y W :=
  sum_nonneg fun i hi => X.nonneg hi fun ξ =>
    sum_nonneg fun j hj => Y.nonneg hj fun t => (hu i j ξ t).1

theorem independent (X : Law ι M Z b) (Y : Law κ M Z b) (hm : 1 ≤ M) (hz : 1 ≤ Z)
    (hu : ∀ i j x t, 0 ≤ W i j x t ∧ W i j x t ≤ 1) :
    ∃ g f, inWindow M Z b g ∧ inWindow M Z b f ∧
      pairMean X Y W ≤ ∑ j ∈ dyad M, ∑ i ∈ dyad M, W i j (g i) (f j) := by
  have ha (i : ℤ) (hi : i ∈ dyad M) := X.choose hm hz hi
    (fun x => ∑ j ∈ dyad M, Y.mean j (W i j x))
    (fun x => sum_nonneg fun j hj => Y.nonneg hj fun t => (hu i j x t).1)
  choose! g hg hg' using ha
  have hb (j : ℤ) (hj : j ∈ dyad M) := Y.choose hm hz hj
    (fun t => ∑ i ∈ dyad M, W i j (g i) t)
    (fun t => sum_nonneg fun i _ => (hu i j (g i) t).1)
  choose! f hf hf' using hb
  refine ⟨g,f,hg,hf,?_⟩
  refine (sum_le_sum hg').trans ?_
  rw [sum_comm]
  exact sum_le_sum fun j hj => (Y.finite_sum hj g hu).le.trans (hf' j hj)

end Rows

end
end
end Complements
