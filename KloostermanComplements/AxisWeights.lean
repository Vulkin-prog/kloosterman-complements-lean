module

public import KloostermanComplements.SquareSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear weights adapted to two distinct directions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles

variable {p d r m : ℕ} {u v : Residue p} {A : Fin r → Point}
    {B : Fin m → Point} {f : Fin r → ℤ → ℂ} {g : Fin m → ℤ → ℂ}

/-- All rows vanish on one direction and none on the other. -/
def Aligned (u v : Residue p) (A : Fin r → Point) : Prop :=
  ∀ i, det (red p (A i)) u = 0 ∧ det (red p (A i)) v ≠ 0

def small (f : Fin r → ℤ → ℂ) : Prop := ∀ i z, ‖f i z‖ ≤ 1

def factor (A : Fin r → Point) (f : Fin r → ℤ → ℂ) (x : Point) : ℂ :=
  ∏ i, f i (dot (A i) x)

theorem small.factor_bound (hf : small f) (A : Fin r → Point) (x : Point) :
    ‖factor A f x‖ ≤ 1 := by
  rw [factor, norm_prod]
  exact prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hf _ _)

theorem join_all {α : Type*} {P : α → Prop} {a : Fin r → α} {b : Fin m → α}
    (ha : ∀ i, P (a i)) (hb : ∀ i, P (b i)) (i : Fin (r+m)) :
    P (Rectangles.join a b i) := by
  rcases covered i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [join_front]; exact hb j
  · rw [join_back]; exact ha j

theorem small.join (hf : small f) (hg : small g) : small (Rectangles.join f g) :=
  join_all (P := fun w : ℤ → ℂ => ∀ z, ‖w z‖ ≤ 1) hf hg

theorem factor_join (A : Fin r → Point) (B : Fin m → Point)
    (f : Fin r → ℤ → ℂ) (g : Fin m → ℤ → ℂ) (x : Point) :
    factor (Rectangles.join A B) (Rectangles.join f g) x = factor A f x * factor B g x := by
  rw [factor, prod_halves r m]
  simp only [join_front,join_back,factor,mul_comm]

/-- Steps perpendicular to a row of A move v. Those from B move u. -/
def targets (r m : ℕ) (u v : Residue p) :=
  Rectangles.join (fun _ : Fin r => v) (fun _ : Fin m => u)

variable [Fact p.Prime]

def offset (d : ℕ) (u v : Residue p) (A : Fin r → Point) (B : Fin m → Point) :=
  walk d (targets r m u v) (Rectangles.join A B)

theorem first_projection (hd : (d:ZMod p) ≠ 0) (ha : Aligned u v A) (hb : Aligned v u B)
    (t : Fin (r+m) → ZMod p) :
    project u (offset d u v A B t) = ∑ i, t (front r m i) := by
  rw [offset, walk, project_sum, sum_halves r m]
  simp only [targets, join_front, join_back, stride_move hd (hb _).2,
    stride_still d v (ha _).1, sum_const_zero, add_zero]

theorem second_projection (hd : (d:ZMod p) ≠ 0) (ha : Aligned u v A) (hb : Aligned v u B)
    (t : Fin (r+m) → ZMod p) :
    project v (offset d u v A B t) = ∑ i, t (back r m i) := by
  rw [offset, walk, project_sum, sum_halves r m]
  simp only [targets, join_front, join_back, stride_move hd (ha _).2,
    stride_still d u (hb _).1, sum_const_zero, zero_add]

theorem offset_size {R : ℝ} (d : ℕ) (u v : Residue p)
    (ha : ∀ i, A i ∈ square R) (hb : ∀ i, B i ∈ square R) (t : Fin (r+m) → ZMod p) :
    offset d u v A B t ∈ square ((↑(r+m:ℕ):ℝ) * (p*(d*R))) :=
  walk_size d _ (join_all (P := fun a => a ∈ square R) ha hb) _

end Plane

end
end
end Complements
