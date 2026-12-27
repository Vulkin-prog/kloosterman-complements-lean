module

public import KloostermanComplements.MatrixRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Encoding a rational linear interval by two integral half-spaces -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Coord where
  a : Point
  b : Point
  d : ℤ

namespace Coord
variable (c : Coord)

def value (u : Frame) : ℤ := dot c.a u.1 + dot c.b u.2
def reads (u : Frame) (z : ℤ) := c.value u = c.d*z
def lowerFace (M : ℝ) : Face :=
  ⟨(-c.d) • c.a,(-c.d) • c.b,⌈-M*(c.d:ℝ)^2⌉⟩
def upperFace (M : ℝ) : Face :=
  ⟨c.d • c.a,c.d • c.b,⌊(2*M)*(c.d:ℝ)^2⌋+1⟩
def cuts (M : ℝ) : Finset Face := {c.lowerFace M,c.upperFace M}

theorem scaled_value (u : Frame) (k : ℤ) :
    ((dot (k • c.a) u.1:ℤ):ℝ) + ((dot (k • c.b) u.2:ℤ):ℝ) =
      k * (c.value u:ℝ) := by
  simp only [value,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Int.cast_add,Int.cast_mul]
  ring

theorem dyadic {M : ℝ} {u : Frame} {z : ℤ} (hd : c.d ≠ 0) (hr : c.reads u z) :
    inside (c.cuts M) u.1 u.2 ↔ z ∈ dyad M := by
  have hp := sq_pos_of_ne_zero (show (c.d:ℝ) ≠ 0 by exact_mod_cast hd)
  have he : c.value u = c.d*z := hr
  have hh : inside (c.cuts M) u.1 u.2 ↔
      (c.lowerFace M).contains u.1 u.2 ∧ (c.upperFace M).contains u.1 u.2 := by
    simp [inside,cuts]
  rw [hh,lowerFace,upperFace,Face.open_face,Face.closed_face,c.scaled_value,c.scaled_value,
    Int.cast_neg,he,Int.cast_mul,mem_dyad]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨lt_of_mul_lt_mul_right (by linarith) hp.le,le_of_mul_le_mul_right (by linarith) hp⟩
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith [mul_lt_mul_of_pos_right h₁ hp,mul_le_mul_of_nonneg_right h₂ hp.le]

theorem cut_card (M : ℝ) : (c.cuts M).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by simp)

end Coord

theorem inside_union (f g : Finset Face) (v x : Point) :
    inside (f ∪ g) v x ↔ inside f v x ∧ inside g v x := by
  simp only [inside,mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩,
    fun ⟨h,g⟩ i hi => hi.elim (h i) (g i)⟩

end Amplification

end
end
end Complements
