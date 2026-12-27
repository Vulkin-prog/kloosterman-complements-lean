module

public import KloostermanComplements.Doubles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic of the two links on a common fibre -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def X (z : Duo) : Point := (z.1.1.m,z.2.1.m)
def B (w : Setting) (z : Duo) : Point := (companion w z.1,companion w z.2)
def matrix (w : Setting) (z : Duo) := (B w z,X z)
def minor (w : Setting) (z : Duo) := det (X z) (B w z)
def skew (z : Duo) := ratio z.1*z.2.1.p*z.2.2.m - ratio z.2*z.1.1.p*z.1.2.m

def strong (w : Setting) (z : Duo) :=
  w.L/w.H^4 < |(minor w z:ℝ)| ∧ skew z ≠ 0

def selected (w : Setting) := (doubles w).filter (strong w)

structure Selected (w : Setting) (z : Duo) : Prop extends Twice w z where
  large : w.L/w.H^4 < |(minor w z:ℝ)|
  independent : skew z ≠ 0

variable {w : Setting} {z : Duo}

@[simp] theorem mem_selected : z ∈ selected w ↔ Selected w z := by
  rw [selected,mem_filter,mem_doubles]
  exact ⟨fun ⟨h,hh,hi⟩ => ⟨h,hh,hi⟩,fun h => ⟨h.toTwice,h.large,h.independent⟩⟩

theorem swap_minor (w : Setting) (z : Duo) : minor w z.swap = -minor w z := by
  simp only [minor,det,X,B,Prod.fst_swap,Prod.snd_swap];ring

theorem Selected.swap (h : Selected w z) : Selected w z.swap := by
  refine ⟨h.toTwice.swap,by rw [swap_minor,Int.cast_neg,abs_neg];exact h.large,?_⟩
  exact sub_ne_zero.mpr (sub_ne_zero.mp h.independent).symm

theorem Selected.ne (h : Selected w z) : minor w z ≠ 0 := by
  exact_mod_cast abs_pos.mp ((div_pos w.Lpos (pow_pos w.Hpos 4)).trans h.large)

namespace Twice
variable (h : Twice w z)
include h

theorem column :
    z.1.1.q * companion w z.2 = z.1.2.q * z.1.2.p * z.2.1.m + w.a * ratio z.2 := by
  rw [h.q,h.Q,h.ell];exact h.last.second_identity

theorem lower_offset :
    ratio z.2*(z.2.1.p*z.2.2.m-companion w z.2) = z.1.2.q*offset w z.2 := by
  rw [h.Q];exact h.last.offset_identity

theorem recover_q :
    minor w z*z.1.1.q = w.a*(ratio z.2*z.1.1.m-ratio z.1*z.2.1.m) :=
  (recover h.first.second_identity h.column).1

theorem recover_Q :
    minor w z*z.1.2.p*z.1.2.q =
      w.a*(ratio z.2*companion w z.1-ratio z.1*companion w z.2) :=
  (recover h.first.second_identity h.column).2

end Twice

end Amplification

end
end
end Complements
