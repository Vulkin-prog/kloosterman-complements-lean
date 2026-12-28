module

public import KloostermanComplements.BoxSides
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.ThreePrimesPart5

/-! # Crossing the divisor cutoff in an arbitrary weighted interval -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

lemma icc_oc (l U : ℕ) : Icc (l+1) U = Ioc l U := by
  ext i
  simp only [mem_Icc,mem_Ioc,Nat.succ_le_iff]

lemma factor_side (hd : 0 < d) :
    (Icc 1 U).filter (fun n => d*n ∈ Icc (l+1) U) = Ioc (l/d) (U/d) := by
  ext n
  rw [mem_filter,icc_oc l U,mem_Ioc,mem_Ioc, Nat.div_lt_iff_lt_mul hd,
    Nat.le_div_iff_mul_le hd, mul_comm n]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  refine mem_Icc.mpr ⟨?_,(Nat.le_mul_of_pos_left _ hd).trans h.2⟩
  by_contra hn
  have hn' : n = 0 := by omega
  rw [hn',mul_zero] at h
  exact Nat.not_lt_zero _ h.1

lemma middle_sum (x : ℝ) (l U : ℕ) (w : ℕ → ℂ) :
    (∑ i ∈ Ioc l U, middle x i * w i) =
      ∑ d ∈ Icc 1 ⌊bpY x⌋₊, ∑ n ∈ (Icc 1 U).filter (IsRoughGt (z0Param x)),
        if d*n ∈ Icc (l+1) U then coeff x d * w (d*n) else 0 := by
  rw [middle,lift_expand]
  refine sum_congr rfl fun d hd => ?_
  rw [← factor_side (mem_Icc.mp hd).1,mul_sum, sum_filter,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  unfold initial
  split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero]

def crossing (x : ℝ) (l U : ℕ) (c : ℂ) (w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 ⌊bpY x⌋₊,
    ∑ p ∈ (Icc 1 ⌊bpZ x⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
      ∑ n ∈ Icc 1 U,
        if bpY x < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧
            d * p * n ∈ Icc (l+1) U
        then c * coeff x d * w (d * p * n) else 0

lemma buchstab (hz : z0Param x ≤ bpZ x) (hy : 1 ≤ bpY x) (l U : ℕ) (c : ℂ) (w : ℕ → ℂ) :
    c * (∑ i ∈ Ioc l U, (middle x - original x) i * w i) = crossing x l U c w := by
  have ho : (∑ i ∈ Ioc l U, original x i * w i) =
      ∑ i ∈ (Icc (l+1) U).filter (IsRoughGt (bpZ x)), w i := by
    simp only [icc_oc,sum_filter,original,initial,ite_mul,one_mul,zero_mul]
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [middle_sum,ho,h5ThreePrimes_buchstab_Icc_expand hz hy (Nat.succ_pos l) w]
  unfold coeff
  rw [sub_sub_cancel,sum_comm]
  simp only [crossing,coeff,mul_sum,mul_ite,mul_zero,mul_assoc]

end
end Complements.RoughBox
