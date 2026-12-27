module

public import KloostermanComplements.GroupLines
public import KloostermanComplements.Position
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compatible choices on primitive columns and their integer correction -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d : ℕ} {D : ℤ} {x y : Point} {w : Point → Point}

/-- A prescribed residue need only be coherent on primitive columns. -/
structure Coherent (d : ℕ) (D : ℤ) (w : Point → Point) : Prop where
  det_eq : ∀ x, primitive x → det x (w x) = D
  congr : ∀ x y, primitive x → primitive y → red d x = red d y → red d (w x) = red d (w y)

theorem prescribed {β : Residue d → Point}
    (hw : ∀ x, primitive x → liftAt x (β (red d x)) D d (w x)) : Coherent d D w := by
  refine ⟨fun x hx => (hw x hx).1,?_⟩
  intro x y hx hy he
  have H := (hw x hx).2
  rw [he] at H
  exact Prod.ext ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (H.1.symm.trans (hw y hy).2.1))
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (H.2.symm.trans (hw y hy).2.2))

theorem prescribed_exists {β : Residue d → Point}
    (hβ : ∀ x, primitive x → det x (β (red d x)) ≡ D [ZMOD (d:ℤ)]) :
    ∃ w : Point → Point, ∀ x, primitive x → liftAt x (β (red d x)) D d (w x) := by
  have H (x : Point) : ∃ v, primitive x → liftAt x (β (red d x)) D d v := by
    by_cases h : primitive x
    · obtain ⟨v,hv⟩ := lift_exists h (hβ x h)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h' => (h h').elim⟩
  exact ⟨fun x => (H x).choose,fun x => (H x).choose_spec⟩

theorem primitive.cancel_mod (hx : primitive x) {u v : ZMod d}
    (h : u • red d x = v • red d x) : u = v := by
  obtain ⟨a,b,he⟩ := hx
  have h' : (a:ZMod d)*x.1 + (b:ZMod d)*x.2 = 1 := by
    rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_add,he,Int.cast_one]
  have h₁ : u*(x.1:ZMod d) = v*x.1 := congrArg Prod.fst h
  have h₂ : u*(x.2:ZMod d) = v*x.2 := congrArg Prod.snd h
  linear_combination (a:ZMod d)*h₁ + (b:ZMod d)*h₂ + (v-u)*h'

theorem red_shift (d : ℕ) (x y : Point) (z : ℤ) :
    red d (shift x y z) = red d x + (z:ZMod d) • red d y := by
  ext <;> simp [red,shift]

namespace Frame
variable (B : Frame p)

theorem red_apply (d : ℕ) (x : Point) :
    red d (B.apply x) = act (red d B.row₁,red d B.row₂) (red d x) :=
  Prod.ext (red_dot _ _ _).symm (red_dot _ _ _).symm

theorem apply_congr (he : red d x = red d y) :
    red d (B.apply x) = red d (B.apply y) := by rw [B.red_apply,he,B.red_apply]

theorem correction_exists (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    ∃ z : ℤ, (p:ℤ) • w (B.apply x) = shift (B.apply (w x)) (B.apply x) z := by
  have h₁ : liftAt (B.apply x) 0 (p*D) 1 (B.apply (w x)) :=
    ⟨by rw [B.det_apply,hw.det_eq _ (B.primitive_of_apply hx)],Int.modEq_one,Int.modEq_one⟩
  have h₂ : liftAt (B.apply x) 0 (p*D) 1 ((p:ℤ) • w (B.apply x)) := by
    refine ⟨?_,Int.modEq_one,Int.modEq_one⟩
    rw [det_swap,det_multiple,det_swap,hw.det_eq _ hx]
    ring
  simpa only [one_mul] using lift_progression hx h₁ h₂

def offset (w : Point → Point) (x : Point) : ℤ :=
  if h : ∃ z : ℤ, (p:ℤ) • w (B.apply x) = shift (B.apply (w x)) (B.apply x) z
  then h.choose else 0

theorem offset_eq (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    (p:ℤ) • w (B.apply x) = shift (B.apply (w x)) (B.apply x) (B.offset w x) := by
  rw [offset,dite_eq_left (B.correction_exists hw hx)]
  exact (B.correction_exists hw hx).choose_spec

theorem offset_mod (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    red d (B.apply (w x)) + (B.offset w x:ZMod d) • red d (B.apply x) =
    (p:ZMod d) • red d (w (B.apply x)) := by
  rw [← red_shift,← B.offset_eq hw hx,red_zsmul,Int.cast_natCast]

theorem offset_congr (hw : Coherent d D w)
    (hx : primitive (B.apply x)) (hy : primitive (B.apply y)) (he : red d x = red d y) :
    (B.offset w x:ZMod d) = B.offset w y := by
  apply hx.cancel_mod
  apply add_left_cancel (a := red d (B.apply (w x)))
  have h := hw.congr x y (B.primitive_of_apply hx) (B.primitive_of_apply hy) he
  rw [B.offset_mod hw hx,hw.congr _ _ hx hy (B.apply_congr he),B.apply_congr h,
    B.apply_congr he,B.offset_mod hw hy]

def periodicOffset (d : ℕ) (w : Point → Point) (a : Residue d) : ZMod d :=
  if h : ∃ x, primitive (B.apply x) ∧ red d x = a then B.offset w h.choose else 0

theorem periodic_eq (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    B.periodicOffset d w (red d x) = B.offset w x := by
  have he : ∃ y, primitive (B.apply y) ∧ red d y = red d x := ⟨x,hx,rfl⟩
  rw [periodicOffset,dite_eq_left he]
  exact B.offset_congr hw he.choose_spec.1 hx he.choose_spec.2

theorem apply_shift (x y : Point) (a : ℤ) :
    B.apply (shift x y a) = shift (B.apply x) (B.apply y) a := by
  simp only [apply,act,shift_eval]
  rfl

theorem offset_prime [Fact p.Prime] (hw : Coherent d D w) (hx : primitive (B.apply x)) :
    (B.offset w x:ZMod p) = correction B.dir (red p x) (red p (w x)) := by
  apply (valid _ _ _ _ ((B.primitive_iff _).mp hx).2).mp
  have he : red p (shift (w x) x (B.offset w x)) =
      shift (red p (w x)) (red p x) (B.offset w x) := by
    ext <;> simp [red,shift]
  rw [← he]
  apply (B.proj_zero _).mpr
  rw [B.apply_shift,← B.offset_eq hw hx,red_zsmul]
  simp

end Frame

end Plane

end
end
end Complements
