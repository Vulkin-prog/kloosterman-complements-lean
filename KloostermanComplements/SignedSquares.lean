module

public import KloostermanComplements.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square sums for a real translated Cauchy kernel -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

def atten (K y : ℝ) := K / (K + |y|)

theorem atten_succ (hk : 1 ≤ K) (j : ℕ) :
    atten K (j:ℝ) ^ 2 ≤ 2*K^2 * (1/(K+j) - 1/(K+↑(j+1:ℕ))) := by
  have hp := zero_lt_one.trans_le hk
  rw [atten,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_add,Nat.cast_one]
  have he : 1/(K+j)-1/(K+(j+1)) = 1/((K+j)*(K+j+1)) := by
    rw [← add_assoc K]
    field_simp
    ring
  rw [div_pow,he,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : K+j+1 ≤ 2*(K+j) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ = K^2*(K+j)*(K+j+1) := by ring
    _ ≤ K^2*(K+j)*(2*(K+j)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

theorem atten_nat (hk : 1 ≤ K) (s : Finset ℕ) :
    ∑ i ∈ s, atten K (i:ℝ) ^ 2 ≤ 2*K := by
  have hp := zero_lt_one.trans_le hk
  let N := s.sup id + 1
  have hs : s ⊆ range N :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (sum_le_sum fun i _ => atten_succ hk i).trans ?_
  rw [← mul_sum,sum_range_sub' (fun i : ℕ => 1/(K+i))]
  simp only [Nat.cast_zero, add_zero]
  have hi := mul_le_mul_of_nonneg_left (sub_le_self (1/K)
    (show 0 ≤ 1/(K+N) by positivity)) (by positivity : 0 ≤ 2*K^2)
  exact hi.trans_eq (by field_simp)

theorem atten_signed (hk : 1 ≤ K) (s : Finset ℤ) :
    ∑ i ∈ s, atten K (i:ℝ) ^ 2 ≤ 4*K := by
  have he (t : Finset ℤ) (hh : (∀ i ∈ t, 0 ≤ i) ∨ ∀ i ∈ t, i < 0) :
      ∑ i ∈ t, atten K (i:ℝ) ^ 2 ≤ 2*K := by
    refine le_trans (le_of_eq ?_) (atten_nat hk (t.image Int.natAbs))
    rw [sum_image]
    · refine sum_congr rfl fun i _ => ?_
      simp [atten]
    intro a ha b hb he
    rcases hh with h|h
    · have h₁ := h a ha
      have h₂ := h b hb
      omega
    have h₁ := h a ha
    have h₂ := h b hb
    omega
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ i)]
  refine (add_le_add (he _ (.inl fun _ hi => (mem_filter.mp hi).2))
    (he _ (.inr fun _ hi => lt_of_not_ge (mem_filter.mp hi).2))).trans_eq (by ring)

def kernel (K x : ℝ) (ξ : ZMod p) := K / (K + distZ (frac ξ - x)*p)

omit [NeZero p] in
theorem kernel_nonneg (hk : 1 ≤ K) (x : ℝ) (ξ : ZMod p) : 0 ≤ kernel K x ξ := by
  have := zero_lt_one.trans_le hk
  unfold kernel distZ
  positivity

theorem kernel_le (hk : 1 ≤ K) (x : ℝ) (ξ : ZMod p) :
    kernel K x ξ ≤ 2 * atten K ((centered ξ x - round (x*p) : ℤ):ℝ) := by
  have hp := zero_lt_one.trans_le hk
  have hu : 0 ≤ distZ (frac ξ-x) * p := by unfold distZ;positivity
  have hd := centered_bound (ξ := ξ) (b := x) (near_iff.mpr le_rfl)
  have he := (abs_sub_le (centered ξ x:ℝ) (x*p) (round (x*p))).trans
    (add_le_add hd (abs_sub_round _))
  rw [kernel,atten,Int.cast_sub,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc, mul_left_comm 2 K]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

theorem kernel_sq (hk : 1 ≤ K) (x : ℝ) (p : ℕ) [NeZero p] :
    (∑ ξ : ZMod p, kernel K x ξ ^ 2) ≤ 16*K := by
  let f (ξ : ZMod p) := centered ξ x - round (x*p)
  have hi : Function.Injective f := by
    intro ξ η h
    have he : centered ξ x = centered η x := by
      unfold f at h
      omega
    simpa only [centered_cast] using congrArg (fun z : ℤ => (z:ZMod p)) he
  refine (sum_le_sum fun ξ _ =>
    pow_le_pow_left₀ (kernel_nonneg hk x ξ) (kernel_le hk x ξ) 2).trans ?_
  simp_rw [mul_pow,← mul_sum]
  have ht := atten_signed hk (univ.image f)
  rw [sum_image hi.injOn] at ht
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2^2)).trans_eq (by ring)

end Peaks

end
end
end Complements
