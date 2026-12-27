module

public import KloostermanComplements.ThirdSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short parameters specifying one pair of linear forms -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

@[ext] structure RowTag where
  p : ℤ
  r : ℤ
  k : ℤ
deriving DecidableEq

@[ext] structure Tag where
  ell : ℤ
  one : RowTag
  two : RowTag
deriving DecidableEq

def mark (w : Setting) (e : Link) : RowTag := ⟨e.1.p,ratio e,offset w e⟩
def tag (w : Setting) (z : Duo) : Tag := ⟨z.1.2.p,mark w z.1,mark w z.2⟩

namespace Tag

def α (v : Tag) (a D : ℤ) := firstRow a D v.ell v.one.r v.two.r v.one.k
def β (v : Tag) (a D : ℤ) := lastRow a D v.ell v.one.r v.two.r v.two.k
def leftDen (v : Tag) (D : ℤ) := v.one.r*v.one.p*v.ell*D
def rightDen (v : Tag) (D : ℤ) := v.two.r*v.two.p*v.ell*D

end Tag

def axisA (w : Setting) (z : Duo) := (tag w z).α w.a (minor w z)
def axisB (w : Setting) (z : Duo) := (tag w z).β w.a (minor w z)

def parallel (A B : Point) := det A B = 0

def clash (w : Setting) (e : Coupling) :=
  (parallel (axisA w e.1) (axisA w e.2) ∨ parallel (axisB w e.1) (axisA w e.2)) ∨
  (parallel (axisA w e.1) (axisB w e.2) ∨ parallel (axisB w e.1) (axisB w e.2))

variable {w : Setting} {z : Duo}

theorem Twice.axes (h : Twice w z) :
    dot (axisA w z) (B w z) = (tag w z).leftDen (minor w z)*z.1.2.m ∧
    dot (axisB w z) (B w z) = (tag w z).rightDen (minor w z)*z.2.2.m :=
  rows_eval h.recover_Q h.first.offset_identity h.lower_offset

theorem Selected.separate (h : Selected w z) :
    det (axisA w z) (axisB w z) ≠ 0 :=
  (rows_independent w.ne h.first.right.ppos.ne' h.ne h.first.rnz h.last.rnz
    h.first.right.qpos.ne' h.recover_Q h.first.offset_identity h.lower_offset).mpr
      (sub_ne_zero.mp h.independent)

theorem Selected.left_den (h : Selected w z) : (tag w z).leftDen (minor w z) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.first.rnz h.first.left.ppos.ne')
    h.first.right.ppos.ne') h.ne

theorem Selected.right_den (h : Selected w z) : (tag w z).rightDen (minor w z) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.last.rnz h.last.left.ppos.ne')
    h.first.right.ppos.ne') h.ne

theorem Selected.left_dot (h : Selected w z) : dot (axisA w z) (B w z) ≠ 0 :=
  h.axes.1.symm ▸ mul_ne_zero h.left_den h.first.right.mpos.ne'

theorem Selected.right_dot (h : Selected w z) : dot (axisB w z) (B w z) ≠ 0 :=
  h.axes.2.symm ▸ mul_ne_zero h.right_den h.last.right.mpos.ne'

theorem Selected.divides {A : Point} (h : Selected w z) (hp : parallel A (axisA w z)) :
    z.1.1.p ∣ companion w z.1 * dot A (B w z) :=
  factor_small h.first.left.prime (w.pool_not_a h.first.left.p) h.first.coprime_prime
    h.first.offset_identity h.axes.1 hp

end Amplification

end
end
end Complements
