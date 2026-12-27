module

public import KloostermanComplements.Prescribed
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common extension through nonprimitive inputs and two finite phases -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles

variable {p d : ℕ} [Fact p.Prime] {D : ℤ} {w : Point → Point} {x : Point}

/-- On added columns only the determinant in the residue field is needed. -/
def extension (p : ℕ) [Fact p.Prime] (D : ℤ) (w : Point → Point) (x : Point) :
    Residue p :=
  if primitive x then red p (w x)
  else if (x.1:ZMod p) = 0 then (-(D:ZMod p)/x.2,0) else (0,(D:ZMod p)/x.1)

theorem extension_det (hw : Coherent d D w) (hx : red p x ≠ 0) :
    det (red p x) (extension p D w x) = D := by
  by_cases h : primitive x
  · rw [extension,ite_eq_left h,red_det,hw.det_eq _ h]
  rw [extension,ite_eq_right h]
  by_cases h₁ : (x.1:ZMod p) = 0
  · have h₂ : (x.2:ZMod p) ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
    rw [ite_eq_left h₁]
    simp [det,red,mul_div_cancel₀ _ h₂]
  rw [ite_eq_right h₁]
  simp [det,red,mul_div_cancel₀ _ h₁]

theorem additive_diff (u v : ZMod p) :
    ZMod.stdAddChar u * star (ZMod.stdAddChar v) = ZMod.stdAddChar (u-v) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  rfl

namespace Frame
variable (B : Frame p)

def twist (D : ℤ) (w : Point → Point) (z : ZMod p) (x : Point) : ℂ :=
  if project B.dir x = 0 then 0 else
    ZMod.stdAddChar (z * correction B.dir (red p x) (extension p D w x))

theorem twist_bound (D : ℤ) (w : Point → Point) (z : ZMod p) (x : Point) :
    ‖B.twist D w z x‖ ≤ 1 := by
  unfold twist
  split <;> simp [AddChar.norm_apply]

theorem twist_eq (hw : Coherent d D w) (hx : primitive (B.apply x)) (z : ZMod p) :
    B.twist D w z x = ZMod.stdAddChar (z * (B.offset w x:ZMod p)) := by
  obtain ⟨hp,hn⟩ := (B.primitive_iff _).mp hx
  rw [twist,ite_eq_right hn,extension,ite_eq_left hp,B.offset_prime hw hx]

theorem twist_pair (hw : Coherent d D w) (z : ZMod p) (C : Frame p) (x : Point) :
    B.twist D w z x * star (C.twist D w z x) =
    kernel ZMod.stdAddChar (z * (D:ZMod p) * det B.dir C.dir) (project B.dir x) (project C.dir x) := by
  unfold twist kernel
  by_cases h₁ : project B.dir x = 0
  · simp [h₁]
  by_cases h₂ : project C.dir x = 0
  · simp [h₂]
  have hx : red p x ≠ 0 := by
    intro he
    exact h₁ (by simp [project,he,dot])
  rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right (mul_ne_zero h₁ h₂),additive_diff,
    ← mul_sub,difference _ _ _ _ h₁ h₂,extension_det hw hx]
  simp only [project,← mul_div_assoc,← mul_assoc]

end Frame

end Plane

end
end
end Complements
