module

public import KloostermanComplements.CyclicLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact finite tent and its overlap count -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
variable {n : ℕ} {ξ : ZMod p}

def overlap (n : ℕ) (ξ : ZMod p) :=
  ((range n) ×ˢ (range n)).filter fun z => (z.1:ZMod p)+ξ = z.2

def tent (n : ℕ) (ξ : ZMod p) := ((overlap n ξ).card:ℝ) / n

omit [NeZero p] in
theorem mem_overlap {i j : ℕ} : (i,j) ∈ overlap n ξ ↔ i < n ∧ j < n ∧ (i:ZMod p)+ξ = j :=
  by simp [overlap,and_assoc]

omit [NeZero p] in
theorem overlap_zero (h : n ≤ p) : (overlap n (0:ZMod p)).card = n := by
  have he : (overlap n (0:ZMod p)).card = (range n).card := by
    refine card_bij (fun z _ => z.1) ?_ ?_ ?_
    · rintro ⟨i,j⟩ hi
      exact mem_range.mpr (mem_overlap.mp hi).1
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc (he : a = c)
      obtain ⟨_,hb,hb'⟩ := mem_overlap.mp ha
      obtain ⟨_,hd,hd'⟩ := mem_overlap.mp hc
      have hh := congrArg ZMod.val (hb'.symm.trans (he ▸ hd' : (a:ZMod p)+0=d))
      rw [ZMod.val_natCast_of_lt (hb.trans_le h),ZMod.val_natCast_of_lt (hd.trans_le h)] at hh
      exact Prod.ext he hh
    · intro i hi
      exact ⟨(i,i),mem_overlap.mpr ⟨mem_range.mp hi,mem_range.mp hi,add_zero _⟩,rfl⟩
  exact he.trans (card_range _)

omit [NeZero p] in
theorem tent_zero (hn : 0 < n) (h : n ≤ p) : tent n (0:ZMod p) = 1 := by
  rw [tent,overlap_zero h,div_self (by positivity)]

omit [NeZero p] in
theorem tent_neg (n : ℕ) (ξ : ZMod p) : tent n (-ξ) = tent n ξ := by
  have he : (overlap n (-ξ)).card = (overlap n ξ).card := by
    refine card_bij (fun z _ => z.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj,he⟩ := mem_overlap.mp h
      exact mem_overlap.mpr ⟨hj,hi,by rw [← he];abel⟩
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj,he⟩ := mem_overlap.mp h
      exact ⟨(j,i),mem_overlap.mpr ⟨hj,hi,by rw [← he];abel⟩,rfl⟩
  rw [tent,tent,he]

omit [NeZero p] in
theorem tent_nn (n : ℕ) (ξ : ZMod p) : 0 ≤ tent n ξ := by unfold tent;positivity

omit [NeZero p] in
theorem tent_lower_nat (n k : ℕ) :
    (n:ℝ)-k ≤ ((overlap n (k:ZMod p)).card:ℝ) := by
  have he : (range (n-k)).card ≤ (overlap n (k:ZMod p)).card := by
    refine card_le_card_of_injOn (fun i => (i,i+k)) ?_ ?_
    · intro i hi
      have hu := mem_range.mp hi
      exact mem_overlap.mpr ⟨by omega,by omega,by simp⟩
    · exact fun _ _ _ _ hh => (Prod.mk.inj hh).1
  rw [card_range] at he
  exact sub_le_iff_le_add.mpr (by exact_mod_cast (show n ≤ (overlap n (k:ZMod p)).card+k by omega))

omit [NeZero p] in
theorem tent_lower (hn : 0 < n) {k : ℤ} (he : (k:ZMod p) = ξ)
    (hk : |(k:ℝ)| ≤ 5/6*n) : 1/6 ≤ tent n ξ := by
  have hu : (k.natAbs:ℝ) ≤ 5/6*n := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact hk
  have ht : 1/6 ≤ tent n (k.natAbs:ZMod p) := by
    rw [tent,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith [tent_lower_nat (p := p) n k.natAbs]
  rw [← he]
  rcases le_total 0 k with h|h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h] at ht
    exact ht
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,tent_neg] at ht
    exact ht

omit [NeZero p] in
theorem tent_support (ht : tent n ξ ≠ 0) : ∃ k : ℤ, (k:ZMod p) = ξ ∧ |(k:ℝ)| ≤ n := by
  have hh : (overlap n ξ).Nonempty := by
    by_contra hn
    simp [tent,not_nonempty_iff_eq_empty.mp hn] at ht
  obtain ⟨⟨i,j⟩,h⟩ := hh
  obtain ⟨hi,hj,he⟩ := mem_overlap.mp h
  refine ⟨(j:ℤ)-i,by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← he];abel,?_⟩
  exact_mod_cast (show |(j:ℤ)-i| ≤ (n:ℤ) by rw [abs_le];omega)

end Spectrum

end
end
end Complements
