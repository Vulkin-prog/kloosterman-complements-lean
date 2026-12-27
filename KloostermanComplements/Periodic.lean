module

public import KloostermanComplements.Packets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact support by integral cuts and a bounded function on the finite quotient -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

theorem Stamped.transport (h : Stamped w p e) (hs : Shift (p.modulus w) (frame w e) u)
    (hd : volume u = p.D) (hi : inside (p.cuts w) u.1 u.2) :
    ∃ y, Stamped w p y ∧ frame w y = u := by
  obtain ⟨hl,hr⟩ := (inside_union _ _ _ _).mp hi
  have hp := p.one_dvd w
  have hp' := p.two_dvd w
  rw [← h.tag1,← h.d] at hl hp
  rw [← h.tag2,← h.d'] at hr hp'
  obtain ⟨i,hi,hui,hti⟩ := h.left.transport hp hs (hd.trans h.d.symm) hl
  have hs' : Shift (p.modulus w) (matrix w e.2) u := by rw [← h.eq];exact hs
  obtain ⟨j,hj,huj,htj⟩ := h.right.transport hp' hs' (hd.trans h.d'.symm) hr
  have hc : Coupled w (i,j) := ⟨hi,hj,hui.trans huj.symm⟩
  have he : packet w (i,j) = p :=
    Packet.ext ((minor_volume w i).trans ((congrArg volume hui).trans hd))
      (hti.trans h.tag1) (htj.trans h.tag2)
  exact ⟨(i,j),⟨hc,fun ha => h.separate (he ▸ hc.clashes.mp ha),he⟩,hui⟩

def allowed (w : Setting) (p : Packet) (v x : Residue (p.modulus w)) :=
  ∃ e, Stamped w p e ∧ red (p.modulus w) (frame w e).1 = v ∧ red (p.modulus w) (frame w e).2 = x

def restriction (w : Setting) (p : Packet) (v x : Residue (p.modulus w)) : ℂ :=
  if allowed w p v x then 1 else 0

theorem unit_restriction (w : Setting) (p : Packet) : Plane.Columns.unit (restriction w p) := by
  intro v x
  rw [restriction]
  split <;> simp

theorem Stamped.coeff (h : Stamped w p e) :
    restriction w p (red (p.modulus w) (frame w e).1) (red (p.modulus w) (frame w e).2) = 1 :=
  ite_eq_left (show allowed w p _ _ from ⟨e,h,rfl,rfl⟩)

theorem support_iff (hd : volume u = p.D) :
    (inside (p.cuts w) u.1 u.2 ∧
      allowed w p (red (p.modulus w) u.1) (red (p.modulus w) u.2)) ↔
      ∃ e, Stamped w p e ∧ frame w e = u := by
  constructor
  · rintro ⟨hi,e,he,hv,hx⟩
    exact he.transport ⟨hv,hx⟩ hd hi
  · rintro ⟨e,he,rfl⟩
    exact ⟨he.in_cuts,e,he,rfl,rfl⟩

theorem support_of_ne {P : ℕ} (Q : Quad P) (hd : volume u = p.D)
    (hn : originalValue (p.cuts w) Q (restriction w p) u.1 u.2 ≠ 0) :
    ∃ e, Stamped w p e ∧ frame w e = u := by
  rw [← support_iff hd]
  refine ⟨?_,?_⟩
  · by_contra he
    exact hn (ite_eq_right he)
  · by_contra he
    apply hn
    simp [originalValue,restriction,he]

end Amplification

end
end
end Complements
