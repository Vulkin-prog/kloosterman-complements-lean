module

public import KloostermanComplements.Position
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translation errors from a one-sided discrete boundary -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane
variable {G : Type*} [AddCommGroup G]

/-- Points for which the forward translate leaves the set. -/
def ends (s : Finset G) (d : G) : Finset G := s.filter (fun x => x+d ∉ s)

theorem bounded_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (B : ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ x ∈ s, f x‖ ≤ s.card * B := by
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le s (n := fun _ => B) hf

omit [AddCommGroup G] in
theorem equal_sizes (s t : Finset G) (h : s.card = t.card)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f y) - ∑ x ∈ t, f x‖ ≤ 2*((s \ t).card:ℝ) := by
  have ha := card_sdiff_add_card_inter s t
  have hb := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at hb
  have eq : (t \ s).card = (s \ t).card := by omega
  have hh (u v : Finset G) :
      (∑ x ∈ u, f x) = (∑ x ∈ u \ v, f x) + ∑ x ∈ u ∩ v, f x := by
    simpa using
      (sum_sdiff (inter_subset_left : u ∩ v ⊆ u) (f := f)).symm
  rw [hh s t, hh t s, inter_comm t s, add_sub_add_right_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (bounded_sum (s \ t) f 1 fun x _ => hf x)
    (bounded_sum (t \ s) f 1 fun x _ => hf x)).trans_eq ?_)
  rw [eq]
  ring

theorem shift_error (s : Finset G) (d : G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y+d)) - ∑ y ∈ s, f y‖ ≤ 2*((ends s d).card:ℝ) := by
  let T (x : G) := x+d
  have hi : Function.Injective T := fun _ _ h => add_right_cancel h
  have he : s.image T \ s = (ends s d).image T := by
    ext x
    simp only [mem_sdiff,mem_image,ends,mem_filter,T]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hne⟩
      exact ⟨y,⟨hy,hne⟩,rfl⟩
    · rintro ⟨y,⟨hy,hne⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,hne⟩
  have a := equal_sizes (s.image T) s (card_image_of_injective s hi) f hf
  rwa [sum_image hi.injOn, he, card_image_of_injective _ hi] at a

theorem nshift_error (s : Finset G) (d : G) (n : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y + n • d)) - ∑ y ∈ s, f y‖ ≤ 2*((ends s d).card:ℝ)*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := shift_error s d (fun x => f (x+n • d)) fun x => hf _
    simp only [add_right_comm _ d (n • d), add_assoc] at h
    rw [Nat.cast_succ, mul_add, mul_one, succ_nsmul, add_comm (_ * (n:ℝ))]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ y ∈ s, f (y+n • d)) _).trans
      (add_le_add h ih)

theorem zshift_error (s : Finset G) (d : G) (n : ℤ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y + n • d)) - ∑ y ∈ s, f y‖ ≤ 2*((ends s d).card:ℝ)*|(n:ℝ)| := by
  obtain ⟨m,rfl|rfl⟩ := n.eq_nat_or_neg
  · simpa only [Int.cast_natCast, Nat.cast_nonneg, abs_of_nonneg, natCast_zsmul] using
      nshift_error s d m f hf
  · have h := nshift_error s d m (fun x => f (x - m • d)) fun x => hf _
    simp only [add_sub_cancel_right] at h
    rw [norm_sub_rev] at h
    simpa [sub_eq_add_neg] using h

abbrev Point := ℤ × ℤ
def east : Point := (1,0)
def north : Point := (0,1)

theorem split_step (d : Point) : d = d.1 • east + d.2 • north := by
  ext <;> simp [east,north]

theorem plane_error (s : Finset Point) (d : Point) (f : Point → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y+d)) - ∑ y ∈ s, f y‖ ≤
      2*((ends s east).card:ℝ)*|(d.1:ℝ)| + 2*((ends s north).card:ℝ)*|(d.2:ℝ)| := by
  have hw (y : Point) : y + d.1 • east + d.2 • north = y+d := by
    rw [add_assoc, ← split_step d]
  have h := zshift_error s east d.1 (fun x => f (x+d.2 • north)) fun x => hf _
  simp only [hw] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ y ∈ s, f (y+d.2 • north)) _).trans
    (add_le_add h (zshift_error s north d.2 f hf))

end Plane

end
end
end Complements
