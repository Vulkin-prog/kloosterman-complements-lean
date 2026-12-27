module

public import KloostermanComplements.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small integral displacements effecting prescribed field translations -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

abbrev Residue (p : ℕ) := ZMod p × ZMod p
def red (p : ℕ) (x : Point) : Residue p := ((x.1:ZMod p),(x.2:ZMod p))

variable {p d : ℕ}

theorem red_add (p : ℕ) (x y : Point) : red p (x+y) = red p x + red p y := by
  ext <;> simp [red]

theorem red_zsmul (p : ℕ) (a : ℤ) (x : Point) :
    red p (a • x) = (a:ZMod p) • red p x := by
  ext <;> simp [red]

theorem red_sum {ι : Type*} (p : ℕ) (s : Finset ι) (x : ι → Point) :
    red p (∑ i ∈ s, x i) = ∑ i ∈ s, red p (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [red]
  | @insert i s hi ih => rw [sum_insert hi, red_add, ih, sum_insert hi]

theorem red_det (p : ℕ) (x y : Point) :
    det (red p x) (red p y) = (det x y:ℤ) := by simp [red,det]

theorem red_dot (p : ℕ) (x y : Point) :
    dot (red p x) (red p y) = (dot x y:ℤ) := by simp [red,dot]

def project (u : Residue p) (x : Point) : ZMod p := dot u (red p x)

theorem project_add (u : Residue p) (x y : Point) :
    project u (x+y) = project u x + project u y := by
  simp [project,red_add,dot,mul_add]
  ring

theorem project_sum {ι : Type*} (u : Residue p) (s : Finset ι) (x : ι → Point) :
    project u (∑ i ∈ s, x i) = ∑ i ∈ s, project u (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [project,dot,red]
  | @insert i s hi ih => rw [sum_insert hi, project_add, ih, sum_insert hi]

theorem project_zsmul (u : Residue p) (a : ℤ) (x : Point) :
    project u (a • x) = a * project u x := by
  rw [project, red_zsmul, project]
  simp [dot]
  ring

theorem project_perp (u : Residue p) (a : Point) :
    project u (perp a) = det (red p a) u := by
  simp [project,perp,red,dot,det]
  ring

theorem dot_add {R : Type*} [CommRing R] (l x y : R × R) :
    dot l (x+y) = dot l x + dot l y := by
  simp [dot]
  ring

theorem dot_zsmul (l x : Point) (a : ℤ) :
    dot l (a • x) = a * dot l x := by
  simp [dot]
  ring

theorem dot_sum {ι : Type*} (u : Point) (s : Finset ι) (x : ι → Point) :
    dot u (∑ i ∈ s, x i) = ∑ i ∈ s, dot u (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih => rw [sum_insert hi, dot_add, ih, sum_insert hi]

variable [Fact p.Prime]

def stride (d : ℕ) (u : Residue p) (a : Point) (t : ZMod p) : Point :=
  ((t / ((d:ZMod p) * det (red p a) u)).val:ℤ) • ((d:ℤ) • perp a)

theorem stride_fixed (d : ℕ) (u : Residue p) (a : Point) (t : ZMod p) :
    dot a (stride d u a t) = 0 := by
  rw [stride,dot_zsmul,dot_zsmul,show dot a (perp a) = 0 by simp [dot,perp]; ring, mul_zero, mul_zero]

theorem stride_period (d : ℕ) (u : Residue p) (a : Point) (t : ZMod p) :
    red d (stride d u a t) = 0 := by
  simp only [stride,red_zsmul,Int.cast_natCast, ZMod.natCast_self, zero_smul, smul_zero]

theorem stride_move (hd : (d:ZMod p) ≠ 0) {u : Residue p} {a : Point}
    (hu : det (red p a) u ≠ 0) (t : ZMod p) :
    project u (stride d u a t) = t := by
  simp only [stride,project_zsmul,project_perp,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ _ (mul_ne_zero hd hu)

theorem stride_still (d : ℕ) (u : Residue p) {v : Residue p} {a : Point}
    (hv : det (red p a) v = 0) (t : ZMod p) :
    project v (stride d u a t) = 0 := by
  rw [stride,project_zsmul,project_zsmul,project_perp,hv,mul_zero,mul_zero]

end Plane

end
end
end Complements
