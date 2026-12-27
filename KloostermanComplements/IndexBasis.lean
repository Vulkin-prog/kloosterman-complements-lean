module

public import KloostermanComplements.ColumnReduction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit oriented basis for each projective line -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

structure Frame (p : ℕ) where
  b : Point
  c : Point
  prim : primitive b
  short : size b ≤ √p
  determinant : det b c = (p:ℤ)
  reduced : size b * size c ≤ 2*(p:ℝ)

variable {p : ℕ} {u x y : Point}

theorem frame_exists [Fact p.Prime] (hx : red p x ≠ 0) :
    ∃ B : Frame p, line p B.b = line p x := by
  obtain ⟨b,hb,hs,hk⟩ := line_vector hx
  obtain ⟨c,hc,hr⟩ := hb.reduced hs
  exact ⟨⟨b,c,hb,hs,hc,hr⟩,hk⟩

namespace Frame
variable (B : Frame p)

def row₁ := (B.b.1,B.c.1)
def row₂ := (B.b.2,B.c.2)
def apply (x : Point) : Point := act (B.row₁,B.row₂) x
def pull (l : Point) : Point := (dot l B.b, dot l B.c)
def key := line p B.b

@[simp] theorem det_rows : det B.row₁ B.row₂ = (p:ℤ) := by
  rw [← B.determinant]
  simp [row₁,row₂,det,mul_comm]

theorem dot_pull (l x : Point) : dot (B.pull l) x = dot l (B.apply x) := by
  simp [apply,pull,row₁,row₂,act,dot]
  ring

theorem col_expansion (x : Point) : B.apply x = x.1 • B.b + x.2 • B.c := by
  ext <;> simp [apply,row₁,row₂,act,dot] <;> ring

theorem det_apply (x y : Point) : det (B.apply x) (B.apply y) = (p:ℤ) * det x y := by
  rw [← B.determinant]
  simp [apply,row₁,row₂,act,dot,det]
  ring

theorem left_cofactor (x : Point) : det (B.apply x) B.c = (p:ℤ) * x.1 := by
  rw [← B.determinant]
  simp [apply,row₁,row₂,act,dot,det]
  ring

theorem right_cofactor (x : Point) : det B.b (B.apply x) = (p:ℤ) * x.2 := by
  rw [← B.determinant]
  simp [apply,row₁,row₂,act,dot,det]
  ring

theorem inj [NeZero p] : Function.Injective B.apply := by
  intro x y he
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  apply Prod.ext
  · apply mul_left_cancel₀ hp
    rw [← B.left_cofactor, he, B.left_cofactor]
  · apply mul_left_cancel₀ hp
    rw [← B.right_cofactor, he, B.right_cofactor]

theorem image_mem (x : Point) : B.apply x ∈ B.key := by
  change det (red p B.b) (red p (B.apply x)) = 0
  rw [red_det, B.right_cofactor]
  simp

theorem c_mem : B.c ∈ B.key := by
  change det (red p B.b) (red p B.c) = 0
  rw [red_det,B.determinant]
  simp

theorem lift_eq [NeZero p] {x v : Point} (h₁ : det v B.c = (p:ℤ)*x.1)
    (h₂ : det B.b v = (p:ℤ)*x.2) : B.apply x = v := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h := B.determinant
  simp only [det] at h₁ h₂ h
  apply Prod.ext
  · apply mul_left_cancel₀ hp
    simp only [apply,row₁,row₂,act,dot]
    linear_combination -B.b.1*h₁ - B.c.1*h₂ + v.1*h
  · apply mul_left_cancel₀ hp
    simp only [apply,row₁,row₂,act,dot]
    linear_combination -B.b.2*h₁ - B.c.2*h₂ + v.2*h

theorem lift_mem [Fact p.Prime] {v : Point} (hv : v ∈ B.key) :
    ∃ x, B.apply x = v := by
  have hbb : red p B.b ≠ 0 := B.prim.red_ne
  obtain ⟨t,ht⟩ := proportional hbb (show det (red p B.b) (red p v) = 0 from hv)
  have hc : det (red p v) (red p B.c) = 0 := by
    rw [ht, det_multiple, show det (red p B.b) (red p B.c) = 0 from B.c_mem, mul_zero]
  change det (red p B.b) (red p v) = 0 at hv
  rw [red_det,ZMod.intCast_zmod_eq_zero_iff_dvd] at hv hc
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hv
  exact ⟨(a,b),B.lift_eq ha hb⟩

end Frame

end Plane

end
end
end Complements
