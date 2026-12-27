module

public import KloostermanComplements.NonzeroMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the first column by disjoint integral cuts -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S L B : ℝ} {M n : ℕ} {u : Point} {s : Finset Point}

def directions : Finset Point := {(1,0),(-1,0),(0,1),(0,-1)}

theorem directions_card : directions.card = 4 := by decide

theorem coordinate (hu : u ∈ directions) (v : Point) :
    |((dot u v:ℤ):ℝ)| ≤ size v := by
  simp only [directions,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> simp [size,dot]

theorem attains (v : Point) :
    ∃ u ∈ directions, ((dot u v:ℤ):ℝ) = size v := by
  unfold size
  rcases max_choice |(v.1:ℝ)| |(v.2:ℝ)| with h|h
  · rcases le_total 0 (v.1:ℝ) with hx|hx
    · exact ⟨(1,0),by simp [directions],by rw [h,abs_of_nonneg hx];simp [dot]⟩
    exact ⟨(-1,0),by simp [directions],by rw [h,abs_of_nonpos hx];simp [dot]⟩
  rcases le_total 0 (v.2:ℝ) with hx|hx
  · exact ⟨(0,1),by simp [directions],by rw [h,abs_of_nonneg hx];simp [dot]⟩
  exact ⟨(0,-1),by simp [directions],by rw [h,abs_of_nonpos hx];simp [dot]⟩

def side (s : Finset Point) (u : Point) (L : ℝ) :=
  below s ((-1:ℤ) • u) (⌊-L⌋+1)

theorem side_mem {v : Point} :
    v ∈ side s u L ↔ v ∈ s ∧ L ≤ ((dot u v:ℤ):ℝ) := by
  rw [side,below,mem_filter,dot_scale_row,neg_one_mul,Int.lt_add_one_iff,Int.le_floor,
    Int.cast_neg,neg_le_neg_iff]

theorem split_sum (s : Finset Point) (u : Point) (L : ℝ) (G : Point → ℂ) :
    ∑ v ∈ visible s, G v = (∑ v ∈ visible (side s u L), G v) +
      ∑ v ∈ visible (below s u ⌈L⌉), G v := by
  have he : visible (side s u L) = (visible s).filter fun v => L ≤ ((dot u v:ℤ):ℝ) := by
    ext x; simp [side_mem,and_assoc,and_comm]
  have he' : visible (below s u ⌈L⌉) =
      (visible s).filter fun v => ¬ L ≤ ((dot u v:ℤ):ℝ) := by
    ext x; simp [below,Int.lt_ceil,and_assoc,and_comm]
  rw [he,he',sum_filter_add_sum_filter_not]

theorem separated_pieces (G : Point → ℂ) (hm : S ≤ M) (I : Finset Point)
    (hi : I ⊆ directions) (hs : Region S M n s)
    (hv : ∀ v ∈ visible s, G v ≠ 0 → ∃ u ∈ I, L ≤ ((dot u v:ℤ):ℝ))
    (h : ∀ t, Region S M (n + I.card) t → separated L t → ‖∑ v ∈ visible t, G v‖ ≤ B) :
    ‖∑ v ∈ visible s, G v‖ ≤ I.card * B := by
  induction I using Finset.induction_on generalizing s n with
  | empty =>
    have he (v : Point) (hx : v ∈ visible s) : G v = 0 := by
      by_contra hn
      simpa using hv v hx hn
    simp [sum_eq_zero he]
  | @insert u I hu ih =>
    have hh := hi (mem_insert_self _ _)
    have h₀ (v : Point) (hx : v ∈ s) : |dot u v| ≤ (M:ℤ) := by
      exact_mod_cast ((coordinate hh v).trans (size_le.mpr (hs.inside hx))).trans hm
    rw [card_insert_of_notMem hu] at h ⊢
    rw [split_sum s u L,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((I.card:ℝ)*B)]
    refine (norm_add_le ..).trans (add_le_add (h _ ?_ ?_) ?_)
    · exact (hs.cut (u := (-1:ℤ) • u) (fun v hx => by
        rw [dot_scale_row,neg_one_mul,abs_neg]; exact h₀ v hx) _).extend (by omega)
    · intro v hx
      exact (side_mem.mp hx).2.trans ((le_abs_self _).trans (coordinate hh v))
    apply ih (fun _ hx => hi (mem_insert_of_mem hx)) (hs.cut h₀ ⌈L⌉)
    · intro v hx hn
      obtain ⟨hx,hp⟩ := mem_visible.mp hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      obtain ⟨a,ha,he⟩ := hv v (mem_visible.mpr ⟨hx,hp⟩) hn
      exact ⟨a,(mem_insert.mp ha).resolve_left (by rintro rfl;exact (Int.lt_ceil.mp hl).not_ge he),he⟩
    · simpa only [show n+1+I.card = n+(I.card+1) by omega] using h

theorem four_pieces (G : Point → ℂ) (hm : S ≤ M)
    (hv : ∀ v ∈ visible (square S), G v ≠ 0 → L ≤ size v)
    (h : ∀ t, Region S M 4 t → separated L t → ‖∑ v ∈ visible t, G v‖ ≤ B) :
    ‖∑ v ∈ visible (square S), G v‖ ≤ 4 * B := by
  have H (v : Point) (hx : v ∈ visible (square S)) (hn : G v ≠ 0) :
      ∃ u ∈ directions, L ≤ ((dot u v:ℤ):ℝ) := by
    obtain ⟨u,hu,he⟩ := attains v
    exact ⟨u,hu,(hv v hx hn).trans_eq he.symm⟩
  simpa only [directions_card,Nat.cast_ofNat] using separated_pieces G hm directions
    Subset.rfl (Region.box S M) H (by simpa [directions_card] using h)

end Columns

end Plane

end
end
end Complements
