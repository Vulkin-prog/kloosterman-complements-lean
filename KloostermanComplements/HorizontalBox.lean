module

public import KloostermanComplements.SameLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restricting the fourth difference while retaining the other three entries -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ τ σ J : Type*} [AddCommGroup K] [Fintype K] [Fintype ι] [Fintype κ]
    [Fintype τ] [Fintype σ] [Nonempty σ] [DecidableEq J]
    {v : σ → J} {L : Finset J} (hl : ∀ i, v i ∈ L) (W : σ → K)

include hl

theorem same_two (X : ι → K) (V : K → ℂ) :
    (Fintype.card σ:ℝ)^2 * two W X V ≤
      L.card * ∑ i, ∑ j ∈ same v i, oneBox X (diff V (W j-W i)) := by
  rw [two,mul_expect]
  refine (expect_le_expect (fun t _ => same_one hl W (diff V (step X t)))).trans_eq ?_
  simp_rw [← mul_expect,expect_sum_comm]
  refine congrArg (fun q : ℝ => L.card*q) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold oneBox delta
  exact expect_congr rfl fun _ _ => congrArg (fun F : K → ℂ => (𝔼 z, F z).re)
    (multiplicativeDerivative_comm V _ _)

theorem same_three (X : ι → K) (Y : κ → K) (V : K → ℂ) :
    (Fintype.card σ:ℝ)^2 * three W X Y V ≤
      L.card * ∑ i, ∑ j ∈ same v i, two X Y (diff V (W j-W i)) := by
  rw [three,mul_expect]
  refine (expect_le_expect (fun t _ => same_two hl W X (diff V (step Y t)))).trans_eq ?_
  simp_rw [← mul_expect,expect_sum_comm]
  refine congrArg (fun q : ℝ => L.card*q) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold two
  refine expect_congr rfl fun t _ => ?_
  rw [show diff (diff V (step Y t)) (W j-W i) = diff (diff V (W j-W i)) (step Y t) from
    multiplicativeDerivative_comm V _ _]

theorem same_four (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) :
    (Fintype.card σ:ℝ)^2 * four W X Y Z V ≤
      L.card * ∑ i, ∑ j ∈ same v i, three X Y Z (diff V (W j-W i)) := by
  rw [four,mul_expect]
  refine (expect_le_expect (fun t _ => same_three hl W X Y (diff V (step Z t)))).trans_eq ?_
  simp_rw [← mul_expect,expect_sum_comm]
  refine congrArg (fun q : ℝ => L.card*q) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold three
  refine expect_congr rfl fun t _ => ?_
  rw [show diff (diff V (step Z t)) (W j-W i) = diff (diff V (W j-W i)) (step Z t) from
    multiplicativeDerivative_comm V _ _]

omit hl [Nonempty σ] in
theorem fourth_first (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) :
    four X Y Z W V = four W X Y Z V := by
  rw [four_comm]
  unfold four
  refine expect_congr rfl fun _ _ => ?_
  rw [three_comm]
  unfold three
  exact expect_congr rfl fun _ _ => two_comm _ _ _

end Shifts

end
end
end Complements
