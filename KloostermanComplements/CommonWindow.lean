module

public import KloostermanComplements.RationalExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regroup the reciprocal phases in a single window independent of the modulus -/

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

def found (q d : ℕ) (h e : ℤ) := ∃ j ∈ active q d h, gap q d h j = e

def slot (q d : ℕ) (h e : ℤ) := if H : found q d h e then H.choose else 0

def weight (q d : ℕ) (h e : ℤ) (J : Finset ℕ) :=
  if found q d h e then coefficient q d h J (slot q d h e) else 0

theorem found.spec (hf : found q d h e) :
    slot q d h e ∈ active q d h ∧ gap q d h (slot q d h e) = e := by
  rw [slot,dite_eq_left hf]
  exact hf.choose_spec

theorem slot_gap (hd : 0 < d) (hj : j ∈ active q d h) :
    slot q d h (gap q d h j) = j := by
  have he : found q d h (gap q d h j) := ⟨j,hj,rfl⟩
  exact gap_injective hd q h (mem_filter.mp he.spec.1).1 (mem_filter.mp hj).1 he.spec.2

theorem weight_bound (hq : 0 < q) (hd : 0 < d) (hJ : Segment M J) (h e : ℤ) :
    ‖weight q d h e J‖ ≤ d*|(e:ℝ)|⁻¹ := by
  unfold weight
  split
  · rename_i hf
    exact (coefficient_bound hq hd hf.spec.1 hJ).trans_eq (by rw [hf.spec.2])
  rw [norm_zero]
  positivity

theorem major_window (hq : 0 < q) (hd : 0 < d) (hu : (d:ℝ)*q/2 ≤ X)
    (h : ℤ) (J : Finset ℕ) (c n : ℕ) :
    major q d h J c n =
      ∑ e ∈ window X, weight q d h e J * mainTerm q c n (slot q d h e) := by
  let s := (active q d h).image (gap q d h)
  have hs : s ⊆ window X := image_subset_iff.mpr fun _ hj => gap_window hq hd hu hj
  rw [← sum_subset hs]
  · unfold s
    rw [sum_image ((gap_injective hd q h).mono (show ↑(active q d h) ⊆ (↑(range q):Set ℕ) from filter_subset ..))]
    refine sum_congr rfl fun j hj => ?_
    have he : found q d h (gap q d h j) := ⟨j,hj,rfl⟩
    rw [weight,ite_eq_left he,slot_gap hd hj]
  intro e _ he
  have hn : ¬found q d h e := fun hf => he (mem_image.mpr hf)
  rw [weight,ite_eq_right hn,zero_mul]

end Central

end
end
end Complements
