module

public import KloostermanComplements.IndexSize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral coordinates of a parallel row -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p : ℕ}

namespace Frame
variable (B : Frame p)

def coords (u : Point) : Point :=
  (det u B.row₂ / (p:ℤ), det B.row₁ u / (p:ℤ))

theorem row_dvd [Fact p.Prime] {a b : Point} (ha : det (red p a) B.dir = 0)
    (hb : det (red p b) B.dir = 0) : (p:ℤ) ∣ det a b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← red_det]
  have h : det B.dir (red p a) = 0 := by rw [det_swap,ha,neg_zero]
  obtain ⟨t,ht⟩ := proportional B.dir_ne h
  rw [ht,det_multiple,det_swap,hb,neg_zero,mul_zero]

theorem coord_eq [Fact p.Prime] {a : Point} (ha : det (red p a) B.dir = 0) :
    det a B.row₂ = (p:ℤ)*(B.coords a).1 ∧ det B.row₁ a = (p:ℤ)*(B.coords a).2 :=
  ⟨(Int.mul_ediv_cancel' (B.row_dvd ha B.row₂_dir)).symm,
    (Int.mul_ediv_cancel' (B.row_dvd B.row₁_dir ha)).symm⟩

theorem pull_coords [Fact p.Prime] {a : Point} (ha : det (red p a) B.dir = 0) :
    B.pull (B.coords a) = a := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd := B.determinant
  obtain ⟨h₁,h₂⟩ := B.coord_eq ha
  simp only [det,row₁,row₂] at hd h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ hp
    simp only [pull,dot]
    linear_combination -B.b.1*h₁ - B.b.2*h₂ + a.1*hd
  · apply mul_left_cancel₀ hp
    simp only [pull,dot]
    linear_combination -B.c.1*h₁ - B.c.2*h₂ + a.2*hd

theorem coord_bound [Fact p.Prime] {a : Point} {M : ℝ} (hf : B.Fits M)
    (ha : det (red p a) B.dir = 0) (hs : size a ≤ M) :
    size (B.coords a) ≤ 2*M*M/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨h₁,h₂⟩ := B.coord_eq ha
  have ha₁ := det_bound hs hf.row₂
  have ha₂ := det_bound hf.row₁ hs
  rw [h₁,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp] at ha₁
  rw [h₂,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp] at ha₂
  rw [le_div_iff₀ hp, mul_comm, size, mul_max_of_nonneg _ _ hp.le]
  exact max_le ha₁ ha₂

theorem row_transfer [Fact p.Prime] {C : Frame p} (h : det B.dir C.dir = 0)
    {a : Point} (ha : det (red p a) C.dir = 0) : det (red p a) B.dir = 0 := by
  obtain ⟨t,ht⟩ := proportional C.dir_ne
    (show det C.dir B.dir = 0 by rw [det_swap,h,neg_zero])
  rw [ht,det_swap,det_multiple,det_swap,ha]
  simp

def code (C : Frame p) : Point × Point := (B.coords C.row₁,B.coords C.row₂)

theorem code_inj [Fact p.Prime] {C E : Frame p}
    (hc : det B.dir C.dir = 0) (he : det B.dir E.dir = 0) (h : B.code C = B.code E) :
    C = E := by
  have h₁ : C.row₁ = E.row₁ := by
    rw [← B.pull_coords (B.row_transfer hc C.row₁_dir),
      ← B.pull_coords (B.row_transfer he E.row₁_dir)]
    exact congrArg B.pull (congrArg Prod.fst h)
  have h₂ : C.row₂ = E.row₂ := by
    rw [← B.pull_coords (B.row_transfer hc C.row₂_dir),
      ← B.pull_coords (B.row_transfer he E.row₂_dir)]
    exact congrArg B.pull (congrArg Prod.snd h)
  have hb : C.b = E.b := Prod.ext (by have e := congrArg Prod.fst h₁; exact e) (by have e := congrArg Prod.fst h₂; exact e)
  have hd : C.c = E.c := Prod.ext (by have e := congrArg Prod.snd h₁; exact e) (by have e := congrArg Prod.snd h₂; exact e)
  cases C; cases E
  congr

theorem code_mem [Fact p.Prime] {C : Frame p} {J : ℝ} (hb : B.Fits (2*J*√p))
    (hc : C.Fits (2*J*√p)) (h : det B.dir C.dir = 0) :
    B.code C ∈ square (8*J^2) ×ˢ square (8*J^2) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he : 8*J^2 = 2*(2*J*√p)*(2*J*√p)/p := by
    rw [eq_div_iff hp.ne']
    linear_combination -8 * J^2 * Real.sq_sqrt hp.le
  rw [he]
  exact mem_product.mpr ⟨size_le.mp (B.coord_bound hb (B.row_transfer h C.row₁_dir) hc.row₁),
    size_le.mp (B.coord_bound hb (B.row_transfer h C.row₂_dir) hc.row₂)⟩

theorem parallel_count [Fact p.Prime] {J : ℝ} (hj : 1 ≤ J) {t : Finset (Frame p)}
    (hb : B.Fits (2*J*√p)) (ht : ∀ C ∈ t, C.Fits (2*J*√p)) :
    ((t.filter (fun C => det B.dir C.dir = 0)).card:ℝ) ≤ 331776*J^8 := by
  let s := t.filter (fun C => det B.dir C.dir = 0)
  let q := square (8*J^2)
  have hm : Set.MapsTo B.code ↑s ↑(q ×ˢ q) := by
    intro C hc
    exact B.code_mem hb (ht _ (mem_filter.mp hc).1) (mem_filter.mp hc).2
  have hi : Set.InjOn B.code ↑s := by
    intro C hc E he H
    exact B.code_inj (mem_filter.mp hc).2 (mem_filter.mp he).2 H
  have hcard := card_le_card_of_injOn B.code hm hi
  rw [card_product] at hcard
  have hq := square_size (show 1 ≤ 8*J^2 by nlinarith)
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul hq hq (by positivity) (by positivity)).trans_eq (by ring)

end Frame

end Plane

end
end
end Complements
