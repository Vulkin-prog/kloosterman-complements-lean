module

public import KloostermanComplements.Periods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The eight interval conditions on a fixed label -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Values where
  q : ℤ
  Q : ℤ
  n : ℤ
  n' : ℤ
  t : ℤ
  t' : ℤ

def values (z : Duo) : Values :=
  ⟨z.1.1.q,z.1.2.q,z.1.1.n,z.2.1.n,z.1.2.m,z.2.2.m⟩

def Tag.faces (v : Tag) (w : Setting) (D : ℤ) :=
  mCoord.cuts w.M ∪ (m'Coord.cuts w.M ∪
  ((v.qCoord w.a D).cuts w.Q ∪ ((v.QCoord w.a D).cuts w.Q ∪
  ((v.nCoord w.a D v.one).cuts w.N ∪ ((v.nCoord w.a D v.two).cuts w.N ∪
  ((v.tCoord w.a D).cuts w.M ∪ (v.t'Coord w.a D).cuts w.M))))))

structure Fits (w : Setting) (D : ℤ) (v : Tag) (u : Frame) (t : Values) : Prop where
  q : (v.qCoord w.a D).reads u t.q
  Q : (v.QCoord w.a D).reads u t.Q
  n : (v.nCoord w.a D v.one).reads u t.n
  n' : (v.nCoord w.a D v.two).reads u t.n'
  left : (v.tCoord w.a D).reads u t.t
  right : (v.t'Coord w.a D).reads u t.t'

structure Ranges (w : Setting) (u : Frame) (t : Values) : Prop where
  m : u.2.1 ∈ dyad w.M
  m' : u.2.2 ∈ dyad w.M
  q : t.q ∈ dyad w.Q
  Q : t.Q ∈ dyad w.Q
  n : t.n ∈ dyad w.N
  n' : t.n' ∈ dyad w.N
  left : t.t ∈ dyad w.M
  right : t.t' ∈ dyad w.M

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}

theorem Twice.fits (h : Twice w z) : Fits w (minor w z) (tag w z) (matrix w z) (values z) :=
  ⟨h.read_q,h.read_Q,h.read_n,h.read_n',h.read_t,h.read_t'⟩

theorem Twice.ranges (h : Twice w z) : Ranges w (matrix w z) (values z) :=
  ⟨h.first.left.m,h.last.left.m,h.first.left.q,h.first.right.q,
    h.first.left.n,h.last.left.n,h.first.right.m,h.last.right.m⟩

theorem Valid.left_den (h : Valid w D v) : v.leftDen D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.r h.p) h.l) h.d

theorem Valid.right_den (h : Valid w D v) : v.rightDen D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.r' h.p') h.l) h.d

theorem Fits.intervals (h : Fits w D v u t) (hv : Valid w D v) :
    inside (v.faces w D) u.1 u.2 ↔ Ranges w u t := by
  simp only [Tag.faces,inside_union]
  rw [mCoord.dyadic one_ne_zero (m_read u),m'Coord.dyadic one_ne_zero (m'_read u),
    Coord.dyadic _ hv.d h.q,Coord.dyadic _ (mul_ne_zero hv.d hv.l) h.Q,
    Coord.dyadic _ (mul_ne_zero hv.d hv.r) h.n,Coord.dyadic _ (mul_ne_zero hv.d hv.r') h.n',
    Coord.dyadic _ hv.left_den h.left,Coord.dyadic _ hv.right_den h.right]
  exact ⟨fun ⟨a,b,c,d,e,f,g,i⟩ => ⟨a,b,c,d,e,f,g,i⟩,
    fun a => ⟨a.m,a.m',a.q,a.Q,a.n,a.n',a.left,a.right⟩⟩

theorem Selected.inside (h : Selected w z) :
    Plane.Columns.inside ((tag w z).faces w (minor w z)) (B w z) (X z) :=
  (h.fits.intervals h.valid).mpr h.ranges

end Amplification

end
end
end Complements
