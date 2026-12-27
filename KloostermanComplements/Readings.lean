module

public import KloostermanComplements.ResidueShift
public import KloostermanComplements.Tags
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eight coordinates read from the matrix and the short parameters -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def mCoord : Coord := ⟨0,(1,0),1⟩
def m'Coord : Coord := ⟨0,(0,1),1⟩

namespace Tag
variable (v : Tag) (a D : ℤ)

def base : Point := (a*v.two.r,-a*v.one.r)
def qCoord : Coord := ⟨0,v.base a,D⟩
def QCoord : Coord := ⟨v.base a,0,D*v.ell⟩
def nCoord (f : RowTag) : Coord := ⟨-(v.base a),f.p • v.base a,D*f.r⟩
def tCoord : Coord := ⟨v.α a D,0,v.leftDen D⟩
def t'Coord : Coord := ⟨v.β a D,0,v.rightDen D⟩

theorem base_value (x : Point) :
    dot (v.base a) x = a*(v.two.r*x.1-v.one.r*x.2) := by
  simp only [base,dot];ring

theorem n_value (f : RowTag) (u : Frame) :
    (v.nCoord a D f).value u = f.p*dot (v.base a) u.2 - dot (v.base a) u.1 := by
  simp [nCoord,Coord.value,dot];ring

theorem n_reads {u : Frame} {q Q n : ℤ} {f : RowTag}
    (hq : (v.qCoord a D).reads u q) (hQ : (v.QCoord a D).reads u Q)
    (he : f.r*n = q*f.p-Q*v.ell) : (v.nCoord a D f).reads u n := by
  simp [Coord.reads,qCoord,QCoord,Coord.value,dot] at hq hQ
  rw [Coord.reads,n_value]
  simp only [dot,nCoord]
  linear_combination f.p*hq - hQ - D*he

theorem get_n {u : Frame} {q Q n : ℤ} {f : RowTag}
    (hd : D ≠ 0) (hq : (v.qCoord a D).reads u q) (hQ : (v.QCoord a D).reads u Q)
    (hn : (v.nCoord a D f).reads u n) : f.r*n = q*f.p-Q*v.ell := by
  simp [Coord.reads,qCoord,QCoord,Coord.value,dot] at hq hQ
  rw [Coord.reads,n_value] at hn
  simp only [dot,nCoord] at hn
  apply mul_left_cancel₀ hd
  linear_combination f.p*hq - hQ - hn

end Tag

theorem m_read (u : Frame) : mCoord.reads u u.2.1 := by
  simp [Coord.reads,mCoord,Coord.value,dot]

theorem m'_read (u : Frame) : m'Coord.reads u u.2.2 := by
  simp [Coord.reads,m'Coord,Coord.value,dot]

variable {w : Setting} {z : Duo}

namespace Twice
variable (h : Twice w z)
include h

theorem read_q : ((tag w z).qCoord w.a (minor w z)).reads (matrix w z) z.1.1.q := by
  simp only [Coord.reads,Coord.value,Tag.qCoord,Tag.base_value,tag,mark,matrix,X]
  simpa [dot] using h.recover_q.symm

theorem read_Q : ((tag w z).QCoord w.a (minor w z)).reads (matrix w z) z.1.2.q := by
  simp only [Coord.reads,Coord.value,Tag.QCoord,Tag.base_value,tag,mark,matrix,B]
  simpa [dot] using h.recover_Q.symm

theorem read_n : ((tag w z).nCoord w.a (minor w z) (tag w z).one).reads (matrix w z) z.1.1.n :=
  Tag.n_reads _ _ _ h.read_q h.read_Q h.first.identity

theorem read_n' : ((tag w z).nCoord w.a (minor w z) (tag w z).two).reads (matrix w z) z.2.1.n := by
  apply Tag.n_reads _ _ _ h.read_q h.read_Q
  change ratio z.2*z.2.1.n = z.1.1.q*z.2.1.p-z.1.2.q*z.1.2.p
  rw [h.q,h.Q,h.ell];exact h.last.identity

theorem read_t : ((tag w z).tCoord w.a (minor w z)).reads (matrix w z) z.1.2.m := by
  simpa [Tag.tCoord,Coord.reads,Coord.value,dot,matrix,axisA] using h.axes.1

theorem read_t' : ((tag w z).t'Coord w.a (minor w z)).reads (matrix w z) z.2.2.m := by
  simpa [Tag.t'Coord,Coord.reads,Coord.value,dot,matrix,axisB] using h.axes.2

end Twice

end Amplification

end
end
end Complements
