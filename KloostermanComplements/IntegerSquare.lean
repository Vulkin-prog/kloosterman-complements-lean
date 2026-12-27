module

public import KloostermanComplements.DiscreteBoundary
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer sections of convex regions and their boundary -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

def realPt (p : Point) : ℝ × ℝ := ((p.1:ℝ),(p.2:ℝ))

def axis (L : ℝ) : Finset ℤ := Icc (-⌊L⌋) ⌊L⌋
def square (L : ℝ) : Finset Point := axis L ×ˢ axis L

variable {L : ℝ} {a : ℤ} {s : Finset Point} {p q : Point}

theorem mem_axis : a ∈ axis L ↔ |(a:ℝ)| ≤ L := by
  rw [← Int.cast_abs, ← Int.le_floor, abs_le, axis, mem_Icc]

theorem mem_square : p ∈ square L ↔ |(p.1:ℝ)| ≤ L ∧ |(p.2:ℝ)| ≤ L := by
  rw [square, mem_product, mem_axis, mem_axis]

theorem axis_size (hl : 1 ≤ L) : ((axis L).card:ℝ) ≤ 3*L := by
  have ha := Int.floor_nonneg.mpr (by linarith : 0 ≤ L)
  rw [axis, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le L]

theorem square_size (hl : 1 ≤ L) : ((square L).card:ℝ) ≤ 9*L^2 := by
  rw [square, card_product, Nat.cast_mul]
  exact (mul_le_mul (axis_size hl) (axis_size hl) (by positivity)
    (by linarith)).trans_eq (by ring)

/-- All lattice points on any real segment with endpoints in s belong to s. -/
def Filled (s : Finset Point) : Prop :=
  ∀ ⦃p⦄, p ∈ s → ∀ ⦃q⦄, q ∈ s → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∀ z, realPt z = a • realPt p + b • realPt q → z ∈ s

theorem Filled.inter {t : Finset Point} (hs : Filled s) (ht : Filled t) :
    Filled (s ∩ t) := by
  intro p hp q hq a b ha hb he z hz
  rw [mem_inter] at hp hq ⊢
  exact ⟨hs hp.1 hq.1 a b ha hb he z hz, ht hp.2 hq.2 a b ha hb he z hz⟩

theorem Filled.restrict (hs : Filled s) {U : Set (ℝ × ℝ)} (hu : Convex ℝ U) :
    Filled (s.filter fun p => realPt p ∈ U) := by
  intro p hp q hq a b ha hb he z hz
  rw [mem_filter] at hp hq ⊢
  exact ⟨hs hp.1 hq.1 a b ha hb he z hz, hz.symm ▸ hu hp.2 hq.2 ha hb he⟩

theorem square_filled (L : ℝ) : Filled (square L) := by
  intro p hp q hq a b ha hb he z hz
  rw [mem_square] at hp hq ⊢
  have h {x y : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) : |a*x+b*y| ≤ L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, he, one_mul])
  change |(realPt z).1| ≤ L ∧ |(realPt z).2| ≤ L
  rw [hz]
  exact ⟨h hp.1 hq.1, h hp.2 hq.2⟩

theorem Filled.step (hs : Filled s) (hp : p ∈ s) {d : Point} {n : ℤ}
    (hn : 1 ≤ n) (hq : p+n • d ∈ s) : p+d ∈ s := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine hs hp hq (((n:ℝ)-1)/n) (1/n) (by exact div_nonneg (by linarith) hn0.le)
    (by positivity) (by field_simp; ring) _ ?_
  ext <;> simp [realPt] <;> field_simp <;> ring

theorem mem_ends {G : Type*} [AddCommGroup G] {s : Finset G} {d x : G} :
    x ∈ ends s d ↔ x ∈ s ∧ x+d ∉ s := mem_filter

theorem Filled.maximal (hs : Filled s) {d : Point} (hp : p ∈ ends s d) (hq : q ∈ s)
    {n : ℤ} (he : p+n • d = q) : n ≤ 0 := by
  by_contra! h
  exact (mem_ends.mp hp).2 (hs.step (mem_ends.mp hp).1 h (he.symm ▸ hq))

theorem Filled.east_bound (hs : Filled s) (H : s ⊆ square L) :
    (ends s east).card ≤ (axis L).card := by
  refine card_le_card_of_injOn Prod.snd (fun p hp =>
    (mem_product.mp (H (mem_ends.mp hp).1)).2) ?_
  intro p hp q hq h
  have hw (p q : Point) (h : p.2 = q.2) : p + (q.1-p.1) • east = q := by
    ext <;> simp [east,h]
  have h₁ := hs.maximal hp (mem_ends.mp hq).1 (hw p q h)
  have h₂ := hs.maximal hq (mem_ends.mp hp).1 (hw q p h.symm)
  exact Prod.ext (by omega) h

theorem Filled.north_bound (hs : Filled s) (H : s ⊆ square L) :
    (ends s north).card ≤ (axis L).card := by
  refine card_le_card_of_injOn Prod.fst (fun p hp =>
    (mem_product.mp (H (mem_ends.mp hp).1)).1) ?_
  intro p hp q hq h
  have hw (p q : Point) (h : p.1 = q.1) : p + (q.2-p.2) • north = q := by
    ext <;> simp [north,h]
  have h₁ := hs.maximal hp (mem_ends.mp hq).1 (hw p q h)
  have h₂ := hs.maximal hq (mem_ends.mp hp).1 (hw q p h.symm)
  exact Prod.ext h (by omega)

/-- Uniform error, including shifts longer than a side of the square. -/
theorem Filled.translate (hs : Filled s) (H : s ⊆ square L) (hl : 1 ≤ L)
    {D : ℝ} {d : Point} (hd : d ∈ square D) (f : Point → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ y ∈ s, f (y+d)) - ∑ y ∈ s, f y‖ ≤ 12*L*D := by
  have he : ((ends s east).card:ℝ) ≤ 3*L :=
    (Nat.cast_le.mpr (hs.east_bound H)).trans (axis_size hl)
  have hn : ((ends s north).card:ℝ) ≤ 3*L :=
    (Nat.cast_le.mpr (hs.north_bound H)).trans (axis_size hl)
  rw [mem_square] at hd
  refine (plane_error s d f hf).trans ?_
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hd.1
    (abs_nonneg _) (by linarith)) (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hd.2
    (abs_nonneg _) (by linarith))).trans_eq (by ring)

end Plane

end
end
end Complements
