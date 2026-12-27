module

public import KloostermanComplements.MoveValues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the defining equations on the determinant surface -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Equations (a ell q Q m b n t : ℤ) (j : RowTag) : Prop where
  diff : j.r*n = q*j.p-Q*ell
  column : q*b = Q*ell*m+a*j.r
  offset : j.r*(j.p*t-b) = Q*j.k

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}

namespace Fits
variable (h : Fits w D v u t)
include h

theorem recover_first : D*t.q = w.a*(v.two.r*u.2.1 - v.one.r*u.2.2) := by
  have he := h.q
  simp only [Tag.qCoord,Coord.reads,Coord.value,Tag.base_value] at he
  simpa [dot] using he.symm

theorem recover_second : D*v.ell*t.Q = w.a*(v.two.r*u.1.1 - v.one.r*u.1.2) := by
  have he := h.Q
  simp only [Tag.QCoord,Coord.reads,Coord.value,Tag.base_value] at he
  simpa [dot] using he.symm

theorem columns (hv : Valid w D v) (hd : volume u = D) :
    t.q*u.1.1 = t.Q*v.ell*u.2.1+w.a*v.one.r ∧
    t.q*u.1.2 = t.Q*v.ell*u.2.2+w.a*v.two.r := by
  have he : delta u.2.1 u.2.2 u.1.1 u.1.2 = D := hd
  refine (recover_iff (he.symm ▸ hv.d : delta u.2.1 u.2.2 u.1.1 u.1.2 ≠ 0)).mpr ?_
  rw [he]
  exact ⟨h.recover_first,h.recover_second⟩

theorem left_offset (hv : Valid w D v) :
    v.one.r*(v.one.p*t.t-u.1.1) = t.Q*v.one.k := by
  have he := h.left
  simp [Tag.tCoord,Tag.α,Tag.leftDen,firstRow,Coord.reads,Coord.value,dot] at he
  apply mul_left_cancel₀ (mul_ne_zero hv.d hv.l)
  linear_combination -he - v.one.k*h.recover_second

theorem right_offset (hv : Valid w D v) :
    v.two.r*(v.two.p*t.t'-u.1.2) = t.Q*v.two.k := by
  have he := h.right
  simp [Tag.t'Coord,Tag.β,Tag.rightDen,lastRow,Coord.reads,Coord.value,dot] at he
  apply mul_left_cancel₀ (mul_ne_zero hv.d hv.l)
  linear_combination -he - v.two.k*h.recover_second

theorem first_line (hv : Valid w D v) (hd : volume u = D) :
    Equations w.a v.ell t.q t.Q u.2.1 u.1.1 t.n t.t v.one :=
  ⟨Tag.get_n _ _ _ hv.d h.q h.Q h.n,(h.columns hv hd).1,h.left_offset hv⟩

theorem last_line (hv : Valid w D v) (hd : volume u = D) :
    Equations w.a v.ell t.q t.Q u.2.2 u.1.2 t.n' t.t' v.two :=
  ⟨Tag.get_n _ _ _ hv.d h.q h.Q h.n',(h.columns hv hd).2,h.right_offset hv⟩

end Fits

end Amplification

end
end
end Complements
