module

public import KloostermanComplements.DualDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover smooth common weights from common interval estimates -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
open FreeNumerator (Segment Logs phase)

theorem short_segment (hJ : Segment M J) (i : ℕ) :
    Segment M (J.filter fun m => m ≤ i) := by
  refine ⟨(filter_subset ..).trans hJ.sub,?_⟩
  intro l hl r hr j hj hk
  exact mem_filter.mpr ⟨hJ.between l (mem_filter.mp hl).1 r (mem_filter.mp hr).1 j hj hk,
    hk.trans (mem_filter.mp hr).2⟩

theorem parts (hs : J ⊆ sourceBand X) (F G : ℕ → ℂ) :
    (∑ m ∈ J, F m * G m) =
      F (⌊4*X⌋₊+1)*(∑ m ∈ J, G m) -
      ∑ i ∈ sourceBand X, (F (i+1)-F i) * ∑ m ∈ J with m ≤ i, G m := by
  simp only [sum_filter,mul_sum]
  conv_rhs => arg 2; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  conv_lhs => rw [telescope (hs hm) F]
  simp only [sub_mul,sum_mul,ite_mul,mul_ite,mul_zero,zero_mul]

theorem abel (hs : J ⊆ sourceBand X) (hJ : Segment M J) (hL : 0 ≤ L)
    (hf : costVariation (sourceBand X) F A)
    (hg : ∀ s, Segment M s → ‖∑ m ∈ s, G m‖ ≤ L) :
    ‖∑ m ∈ J, F m * G m‖ ≤ 41*A*L := by
  rw [parts hs]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  have ha := (norm_nonneg _).trans (hf.1 0)
  have he : ‖∑ i ∈ sourceBand X, (F (i+1)-F i) * ∑ m ∈ J with m ≤ i, G m‖ ≤
      40*A*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hf.2 hL)
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg _ (short_segment hJ i)) (norm_nonneg _)
  exact (add_le_add (mul_le_mul (hf.1 _) (hg _ hJ) (norm_nonneg _) ha) he).trans_eq (by ring)

end Central

end
end
end Complements
