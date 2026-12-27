module

public import KloostermanComplements.SmallSlope
public import KloostermanComplements.Draws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weak tail bound for all indexed directions, including zeros -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane
variable {R : ℕ} {H : ℝ}

def outliers (k : Fin R) (H : ℝ) :=
  univ.filter fun q : Fin R × Fin R =>
    direction q.1 q.2 k = 0 ∨ size (redPair (direction q.1 q.2 k)) < H

theorem outlier_count (k : Fin R) (hh : 0 ≤ H) :
    ((outliers k H).card:ℝ) ≤ 1 + 54*H*R := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  refine FreeNumerator.count_or (fun q => direction q.1 q.2 k = 0) ?_
    (slope_count hr hh (fun q => direction q.1 q.2 k) (fun _ _ _ _ he => direction_inj k he) ?_)
  · have hs : ((outliers k H).filter fun q => direction q.1 q.2 k = 0) ⊆ {(k,k)} := by
      rintro ⟨i,j⟩ h
      exact mem_singleton.mpr (direction_zero.mp (mem_filter.mp h).2)
    simpa using (Nat.cast_le.mpr (card_le_card hs) :
      (((outliers k H).filter fun q => direction q.1 q.2 k = 0).card:ℝ) ≤
        (({(k,k)}:Finset (Fin R × Fin R)).card:ℝ))
  · intro q h
    obtain ⟨hs,hn⟩ := mem_filter.mp h
    exact ⟨hn,direction_le _ _ _,((mem_filter.mp hs).2.resolve_left hn).le⟩

theorem tail_mean (k : Fin R) (hh : 0 ≤ H) (F G : Fin R → Fin R → ℝ)
    (hf : ∀ i j, F i j ≤ 1) (hg : ∀ i j, 0 ≤ G i j)
    (he : ∀ i j, direction i j k ≠ 0 → H ≤ size (redPair (direction i j k)) →
      F i j ≤ G i j) :
    (𝔼 i, 𝔼 j, F i j) ≤ 1/(R:ℝ)^2 + 54*H/R + 𝔼 i, 𝔼 j, G i j := by
  let C (q : Fin R × Fin R) : ℝ := if q ∈ outliers k H then 1 else 0
  have hp : (0:ℝ) < R := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have hc : (𝔼 q, C q) ≤ 1/(R:ℝ)^2 + 54*H/R := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    unfold C
    rw [sum_boole,show (univ.filter fun q => q ∈ outliers k H) = outliers k H by ext;simp]
    exact (div_le_div_of_nonneg_right (outlier_count k hh) (by positivity)).trans_eq (by
      field_simp)
  rw [← expect_product',← expect_product',univ_product_univ]
  refine le_trans ?_ (add_le_add_left hc _)
  rw [← expect_add_distrib]
  refine expect_le_expect ?_
  rintro ⟨i,j⟩ _
  by_cases ht : (i,j) ∈ outliers k H
  · rw [show C (i,j) = 1 from ite_eq_left ht]
    exact (hf i j).trans (le_add_of_nonneg_right (hg _ _))
  rw [show C (i,j) = 0 from ite_eq_right ht,zero_add]
  simp only [outliers,mem_filter,mem_univ,true_and,not_or,not_lt] at ht
  exact he _ _ ht.1 ht.2

end Shifts

end
end
end Complements
