module

public import KloostermanComplements.BandIncidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating remote samples from the mass in convex boundary strips -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L δ H W : ℝ} {d h T : ℕ} {D : ℤ} {β : Residue d}
  {U : Route D β} {v : Point} {s : Finset Point} {c : Cell T}
  {F : Finset Face} {A : Point → ℂ} [NeZero T]

def sliceWeight (U : Route D β) (c : Cell T) (A : Point → ℂ) (v : Point) :=
  A v * (kernel c.2 (U.x v):ℂ)

def original (U : Route D β) (F : Finset Face) (h : ℕ) (c : Cell T)
    (A : Point → ℂ) (v : Point) : ℂ :=
  if inside F ((h:ℤ) • v) (U.atCell c v) then sliceWeight U c A v else 0

def approximate (U : Route D β) (F : Finset Face) (h : ℕ) (c : Cell T)
    (A : Point → ℂ) (v : Point) : ℂ :=
  if test F h d c v then sliceWeight U c A v else 0

def nearMass (U : Route D β) (W : ℝ) (h : ℕ) (c : Cell T) (v : Point) (f : Face) :=
  if f.close W h d c v then kernel c.2 (U.x v) else 0

theorem near_nonneg (U : Route D β) (W : ℝ) (h : ℕ) (c : Cell T) (v : Point) (f : Face) :
    0 ≤ nearMass U W h c v f := by unfold nearMass;split;exact nonneg _ _;exact le_rfl

theorem simple_error (ha : ‖A v‖ ≤ 1) :
    ‖original U F h c A v - approximate U F h c A v‖ ≤ kernel c.2 (U.x v) := by
  have hh : ‖sliceWeight U c A v‖ ≤ kernel c.2 (U.x v) := by
    rw [sliceWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg _ _)]
    exact mul_le_of_le_one_left (nonneg _ _) ha
  unfold original approximate
  split_ifs <;> simp only [sub_self,norm_zero,sub_zero,zero_sub,norm_neg] <;>
    first | exact hh | exact nonneg _ _

variable [NeZero d]

theorem cell_error (hv : primitive v) (hl : 0 < L) (hlv : L ≤ size v) (hs : size v ≤ S)
    (hf : ∀ f ∈ F, Face.low H f) (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (ha : ‖A v‖ ≤ 1) :
    ‖original U F h c A v - approximate U F h c A v‖ ≤
      1/((T:ℝ)^2*δ^2) + ∑ f ∈ F, nearMass U W h c v f := by
  have hn := sum_nonneg (s := F) (fun f _ => near_nonneg U W h c v f)
  rcases le_total δ |residual c.2 (U.x v)| with he|he
  · exact (simple_error ha).trans ((distant _ _ hd he).trans (le_add_of_nonneg_right hn))
  by_cases hh : ∀ f ∈ F, ¬ f.close W h d c v
  · have hi := unchanged hv hl hlv hs hf he hw hh
    unfold original approximate
    rw [propext hi,sub_self,norm_zero]
    exact add_nonneg (by positivity) hn
  push Not at hh
  obtain ⟨f,hf,hc⟩ := hh
  have ht := single_le_sum (f := nearMass U W h c v) (fun i _ => near_nonneg _ _ _ _ _ _) hf
  unfold nearMass at ht
  rw [ite_eq_left hc] at ht
  exact (simple_error ha).trans (ht.trans (le_add_of_nonneg_left (by positivity)))

omit [NeZero d] in
theorem approximate_sum (s : Finset Point) (F : Finset Face) (U : Route D β) (h : ℕ)
    (c : Cell T) (A : Point → ℂ) :
    ∑ v ∈ visible s, approximate U F h c A v =
    ∑ v ∈ visible (slice s F h d c), sliceWeight U c A v := by
  have he : visible (slice s F h d c) = (visible s).filter (test F h d c) := by
    ext x; simp [slice,and_assoc,and_comm,and_left_comm]
  rw [he,sum_filter]
  rfl

omit [NeZero d] in
theorem near_sum (s : Finset Point) (f : Face) (U : Route D β) (h : ℕ) (c : Cell T) (W : ℝ) :
    ∑ v ∈ visible s, nearMass U W h c v f =
    ∑ v ∈ visible (band s W h d c f), kernel c.2 (U.x v) := by
  have he : visible (band s W h d c f) = (visible s).filter (f.close W h d c) := by
    ext x; simp [band,and_assoc,and_comm,and_left_comm]
  rw [he,sum_filter]
  rfl

variable {B R : ℝ} {p : ℕ} {Q : Quad p}

def remote (S δ : ℝ) (T : ℕ) := 9*S^2*(1/((T:ℝ)^2*δ^2))

theorem error_sum (hl : 0 < L) (hs : 1 ≤ S) (hi : s ⊆ square S) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (ha : ∀ v, ‖A v‖ ≤ 1) (U : Route D β) (h : ℕ) (c : Cell T) :
    ‖(∑ v ∈ visible s, original U F h c A v) -
        ∑ v ∈ visible s, approximate U F h c A v‖ ≤
      remote S δ T + ∑ f ∈ F, ∑ v ∈ visible (band s W h d c f), kernel c.2 (U.x v) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hh (v : Point) (hx : v ∈ visible s) :=
    cell_error (U := U) (h := h) (c := c) (mem_visible.mp hx).2 hl
      (hv v (mem_visible.mp hx).1) (size_le.mpr (hi (mem_visible.mp hx).1)) hf hw hd (ha v)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  simp_rw [near_sum]
  have hc : ((visible s).card:ℝ) ≤ 9*S^2 :=
    (Nat.cast_le.mpr (card_le_card (Subset.trans (filter_subset _ _) hi))).trans (square_size hs)
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl

end Columns

end Plane

end
end
end Complements
