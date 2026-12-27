module

public import KloostermanComplements.RationalLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common nonzero harmonic window for all the lifts -/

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

def window (X : ℝ) : Finset ℤ := (Plane.axis X).erase 0

theorem mem_window : e ∈ window X ↔ e ≠ 0 ∧ |(e:ℝ)| ≤ X := by
  rw [window,mem_erase,mem_axis]

theorem window_sum (h : Logs X Z) : ∑ e ∈ window X, |(e:ℝ)|⁻¹ ≤ 2*Z := by
  have hp := h.xp
  have hx := h.x
  have hl (i : ℤ) (hi : i ∈ window X) : |i| ≤ (⌊X⌋₊:ℤ) := by
    have hu := (mem_window.mp hi).2
    have hh : i.natAbs ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hu)
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hh)
  have ht := Nat.floor_pos.mpr hx
  have hb : Peaks.harmonicMass ⌊X⌋₊ ≤ Z := by
    refine (Peaks.harmonic_upper _).trans (le_trans ?_ h.l)
    exact add_le_add (le_refl _) (Real.log_le_log (by positivity)
      ((Nat.floor_le hp.le).trans (by linarith)))
  rw [← sum_filter_add_sum_filter_not (window X) (fun i => 0 ≤ i),two_mul]
  exact add_le_add ((signed_half _ _ (fun i hi => hl i (mem_filter.mp hi).1)
    (.inl fun _ hi => (mem_filter.mp hi).2)).trans hb)
    ((signed_half _ _ (fun i hi => hl i (mem_filter.mp hi).1)
      (.inr fun _ hi => lt_of_not_ge (mem_filter.mp hi).2)).trans hb)

theorem gap_window (hq : 0 < q) (hd : 0 < d) (hu : (d:ℝ)*q/2 ≤ X)
    (hj : j ∈ active q d h) : gap q d h j ∈ window X :=
  mem_window.mpr ⟨(mem_filter.mp hj).2,(gap_bound hq hd _ _).trans hu⟩

theorem gap_sum (hx : Logs X Z) (hq : 0 < q) (hd : 0 < d) (hu : (d:ℝ)*q/2 ≤ X)
    (h : ℤ) : ∑ j ∈ active q d h, |(gap q d h j:ℝ)|⁻¹ ≤ 2*Z := by
  refine le_trans ?_ (window_sum hx)
  exact sum_le_sum_of_injOn (gap q d h) ((gap_injective hd q h).mono (filter_subset ..))
    (image_subset_iff.mpr fun _ hj => gap_window hq hd hu hj) (fun _ _ => le_rfl)
    (fun _ _ _ => by positivity)

theorem remove_zero [NeZero q] (hc : c.Coprime q) (hd : 0 < d) (hw : (d:ℝ) ≤ W)
    (h : ℤ) (n : ℕ) (F : ℕ → ℂ) :
    ∑ j ∈ range q, F j * stripped q W c n j =
      ∑ j ∈ active q d h, F j * stripped q W c n j := by
  symm
  refine sum_subset (filter_subset ..) fun j hj hj' => ?_
  have hz : gap q d h j = 0 := by
    by_contra hn
    exact hj' (mem_filter.mpr ⟨hj,hn⟩)
  rw [small_mode hc ((Nat.cast_le.mpr (gap_zero (NeZero.pos _) hd hz)).trans hw),mul_zero]

end Central

end
end
end Complements
