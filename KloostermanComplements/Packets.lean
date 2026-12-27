module

public import KloostermanComplements.RebuildDuo
public import KloostermanComplements.Clashes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Labels for the nonparallel contribution and uniqueness on a fixed matrix -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

@[ext] structure Packet where
  D : ℤ
  one : Tag
  two : Tag
deriving DecidableEq

def packet (w : Setting) (e : Coupling) : Packet := ⟨minor w e.1,tag w e.1,tag w e.2⟩
def frame (w : Setting) (e : Coupling) := matrix w e.1

namespace Packet
variable (p : Packet) (w : Setting)

def period := p.one.period w.a p.D * p.two.period w.a p.D
def modulus := (p.period w).natAbs
def cuts := p.one.faces w p.D ∪ p.two.faces w p.D
def clash :=
  (parallel (p.one.α w.a p.D) (p.two.α w.a p.D) ∨ parallel (p.one.β w.a p.D) (p.two.α w.a p.D)) ∨
  (parallel (p.one.α w.a p.D) (p.two.β w.a p.D) ∨ parallel (p.one.β w.a p.D) (p.two.β w.a p.D))

theorem divides : p.period w ∣ (p.modulus w:ℤ) := by
  rw [modulus,Int.natCast_natAbs]
  rcases le_total 0 (p.period w) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact dvd_neg.mpr (dvd_refl _)

theorem one_dvd : p.one.period w.a p.D ∣ (p.modulus w:ℤ) :=
  dvd_trans (dvd_mul_right _ _) (p.divides w)

theorem two_dvd : p.two.period w.a p.D ∣ (p.modulus w:ℤ) :=
  dvd_trans (dvd_mul_left _ _) (p.divides w)

end Packet

def packets (w : Setting) := (distinct w).image (packet w)
def fiber (w : Setting) (p : Packet) := (distinct w).filter fun e => packet w e = p

structure Stamped (w : Setting) (p : Packet) (e : Coupling) : Prop extends Coupled w e where
  proper : ¬ clash w e
  id : packet w e = p

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

theorem mem_fiber : e ∈ fiber w p ↔ Stamped w p e := by
  rw [fiber,mem_filter,distinct,mem_filter,mem_triples]
  exact ⟨fun ⟨⟨hc,hn⟩,he⟩ => ⟨hc,hn,he⟩,fun h => ⟨⟨h.toCoupled,h.proper⟩,h.id⟩⟩

theorem mem_packets : p ∈ packets w ↔ ∃ e, Stamped w p e := by
  rw [packets,mem_image]
  simp only [← mem_fiber,fiber,mem_filter]

theorem Coupled.minors (h : Coupled w e) : minor w e.1 = minor w e.2 := by
  rw [minor_volume,minor_volume,h.eq]

theorem Coupled.clashes (h : Coupled w e) : clash w e ↔ (packet w e).clash w := by
  simp only [clash,axisA,axisB,h.minors,Packet.clash,packet]

namespace Stamped
variable (h : Stamped w p e)
include h

theorem d : minor w e.1 = p.D := congrArg Packet.D h.id
theorem d' : minor w e.2 = p.D := h.minors.symm.trans h.d
theorem tag1 : tag w e.1 = p.one := congrArg Packet.one h.id
theorem tag2 : tag w e.2 = p.two := congrArg Packet.two h.id
theorem surface : volume (frame w e) = p.D := h.d
theorem first : Valid w p.D p.one := by rw [← h.d,← h.tag1];exact h.left.valid
theorem last : Valid w p.D p.two := by rw [← h.d',← h.tag2];exact h.right.valid
theorem separate : ¬ p.clash w := by rw [← h.id,← h.clashes];exact h.proper

theorem inject (hy : Stamped w p y) (hu : frame w e = frame w y) : e = y :=
  Prod.ext (tag_unique hy.left h.left hu (h.tag1.trans hy.tag1.symm))
    (tag_unique hy.right h.right (h.eq.symm.trans (hu.trans hy.eq)) (h.tag2.trans hy.tag2.symm))

theorem in_cuts : inside (p.cuts w) (frame w e).1 (frame w e).2 := by
  rw [Packet.cuts,inside_union,frame]
  constructor
  · rw [← h.d,← h.tag1];exact h.left.inside
  · rw [← h.d',← h.tag2,h.eq];exact h.right.inside

end Stamped

end Amplification

end
end
end Complements
