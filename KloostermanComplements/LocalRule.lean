module

public import KloostermanComplements.Prescribed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extending a prescription given only where the weight is supported -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {d : ℕ} {D : ℤ} {s : Finset Point} {w : Point → Point} {β : Residue d → Residue d}

def represent (a : Residue d) : Point := (a.1.val,a.2.val)

theorem red_represent [NeZero d] (a : Residue d) : red d (represent a) = a := by
  ext <;> simp [represent,red]

theorem residue_lift [NeZero d] {x : Point} {a : Residue d} (hx : primitive x)
    (h : det (red d x) a = (D:ZMod d)) :
    ∃ y, det x y = D ∧ red d y = a := by
  have he : det x (represent a) ≡ D [ZMOD (d:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,← red_det,red_represent,h]
  obtain ⟨y,hy,h₁,h₂⟩ := lift_exists hx he
  refine ⟨y,hy,?_⟩
  exact (Prod.ext ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h₁.symm)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h₂.symm) : red d y = red d (represent a)).trans
      (red_represent a)

def completeRule (D : ℤ) (β : Residue d → Residue d) (a : Residue d) : Residue d :=
  if det a (β a) = (D:ZMod d) then β a
  else if h : ∃ b, det a b = (D:ZMod d) then h.choose else 0

theorem rule_det (D : ℤ) (β : Residue d → Residue d) {x : Point} (hx : primitive x) :
    det (red d x) (completeRule D β (red d x)) = D := by
  obtain ⟨y,he⟩ := hx.complete D
  have hb : ∃ b, det (red d x) b = (D:ZMod d) := ⟨red d y,by rw [red_det,he]⟩
  unfold completeRule
  split
  · assumption
  exact hb.choose_spec

theorem extend_rule [NeZero d] (h : ∀ x ∈ visible s,
    det x (w x) = D ∧ red d (w x) = β (red d x)) :
    ∃ g : Point → Point, Coherent d D g ∧ ∀ x ∈ visible s, g x = w x := by
  have ex (x : Point) : ∃ y, (primitive x →
      det x y = D ∧ red d y = completeRule D β (red d x)) ∧ (x ∈ visible s → y = w x) := by
    by_cases hm : x ∈ visible s
    · obtain ⟨hd,hb⟩ := h x hm
      have ha : det (red d x) (β (red d x)) = (D:ZMod d) := by rw [← hb,red_det,hd]
      exact ⟨w x,fun _ => ⟨hd,by rw [completeRule,ite_eq_left ha,hb]⟩,fun _ => rfl⟩
    by_cases hx : primitive x
    · obtain ⟨y,hy⟩ := residue_lift hx (rule_det D β hx)
      exact ⟨y,fun _ => hy,fun h => (hm h).elim⟩
    exact ⟨0,fun h => (hx h).elim,fun h => (hm h).elim⟩
  refine ⟨fun x => (ex x).choose,⟨fun x hx => ((ex x).choose_spec.1 hx).1,?_⟩,
    fun x => (ex x).choose_spec.2⟩
  intro x y hx hy he
  rw [((ex x).choose_spec.1 hx).2,((ex y).choose_spec.1 hy).2,he]

/-- Every compatible prescription admits a choice on all primitive columns. -/
theorem full_rule [NeZero d] (h : ∀ x, primitive x →
    det (red d x) (β (red d x)) = (D:ZMod d)) :
    ∃ w : Point → Point, ∀ x, primitive x →
      det x (w x) = D ∧ red d (w x) = β (red d x) := by
  have ex (x : Point) : ∃ y, primitive x →
      det x y = D ∧ red d y = β (red d x) := by
    by_cases hx : primitive x
    · obtain ⟨y,hy⟩ := residue_lift hx (h x hx)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (hx h).elim⟩
  exact ⟨fun x => (ex x).choose,fun x => (ex x).choose_spec⟩

end Plane

end
end
end Complements
