module

public import KloostermanComplements.FirstColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform split at a real cutoff in the sum over common divisors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S A B C : ℝ} {M n : ℕ}

theorem telescope_step (h : 1 ≤ n) :
    (1:ℝ)/(n:ℝ)^2 ≤ (-2:ℝ)/((n+1:ℕ):ℝ) - (-2:ℝ)/n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h
  have hp : (0:ℝ) < n := by linarith
  push_cast
  field_simp
  linarith

theorem reciprocal_tail (ha : 0 < A) (M : ℕ) :
    ∑ i ∈ Ico (⌊A⌋₊+1) (M+1), (1:ℝ)/(i:ℝ)^2 ≤ 2/A := by
  by_cases hm : ⌊A⌋₊ ≤ M
  · have hl : A < ((⌊A⌋₊+1:ℕ):ℝ) := by simpa using Nat.lt_floor_add_one A
    refine le_trans (sum_le_sum (s := Ico (⌊A⌋₊+1) (M+1))
      (fun i hi => telescope_step (by obtain ⟨_,_⟩ := mem_Ico.mp hi;omega : 1 ≤ i))) ?_
    rw [sum_Ico_sub (fun k : ℕ => (-2:ℝ)/k) (Nat.succ_le_succ hm)]
    have hh : (-2:ℝ)/((M+1:ℕ):ℝ) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    rw [neg_div,neg_div,sub_neg_eq_add]
    refine le_trans (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))) ?_
    exact div_le_div_of_nonneg_left (by norm_num) ha hl.le
  · rw [Ico_eq_empty_of_le (by omega),sum_empty]
    positivity

theorem divisor_split (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C) (f : ℕ → ℝ)
    (h₁ : ∀ i ∈ Icc 1 M, f i ≤ B) (h₂ : ∀ i ∈ Icc 1 M, f i ≤ C/(i:ℝ)^2) :
    ∑ i ∈ Icc 1 M, f i ≤ A * B + C * (2/A) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 M) (fun i => i ≤ ⌊A⌋₊)]
  apply add_le_add
  · have sub : ((Icc 1 M).filter fun i => i ≤ ⌊A⌋₊) ⊆ Icc 1 ⌊A⌋₊ :=
      fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    refine (sum_le_sum (fun i hi => h₁ i (mem_filter.mp hi).1)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans
      (by simpa using Nat.floor_le ha.le)) hb
  · have he : ((Icc 1 M).filter fun i => ¬ i ≤ ⌊A⌋₊) = Ico (⌊A⌋₊+1) (M+1) := by
      ext k
      simp only [mem_filter,mem_Icc,mem_Ico]
      omega
    refine (sum_le_sum (fun i hi => h₂ i (mem_filter.mp hi).1)).trans ?_
    rw [he]
    simp_rw [show ∀ i : ℕ, C/(i:ℝ)^2 = C * (1/(i:ℝ)^2) from fun i => by ring]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (reciprocal_tail ha M) hc

end Columns

end Plane

end
end
end Complements
