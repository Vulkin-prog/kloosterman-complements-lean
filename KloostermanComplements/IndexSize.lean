module

public import KloostermanComplements.IndexPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for a determinant, a row and the inverse image of a square -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p : ℕ} {u v : Point} {S T : ℝ}

theorem size_perp (x : Point) : size (perp x) = size x := by
  simp [size,perp,max_comm]

theorem dot_bound (hu : size u ≤ S) (hv : size v ≤ T) :
    |((dot u v:ℤ):ℝ)| ≤ 2*S*T := by
  have H := (size_nonneg u).trans hu
  simp only [dot, Int.cast_add,Int.cast_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ((size_fst _).trans hu) ((size_fst _).trans hv)
    (abs_nonneg _) H) (mul_le_mul ((size_snd _).trans hu) ((size_snd _).trans hv)
    (abs_nonneg _) H)).trans_eq (by ring)

theorem det_bound (hu : size u ≤ S) (hv : size v ≤ T) :
    |((det u v:ℤ):ℝ)| ≤ 2*S*T := by
  rw [show det u v = dot (perp u) v by simp [dot,det,perp]; ring]
  exact dot_bound ((size_perp _).le.trans hu) hv

theorem size_sq_le (x : Point) : size x ^ 2 ≤ ((dot x x:ℤ):ℝ) := by
  simp only [dot, Int.cast_add, Int.cast_mul, size]
  rcases max_choice |(x.1:ℝ)| |(x.2:ℝ)| with h|h <;> rw [h,sq_abs] <;> nlinarith

theorem max_size (u : Point) (hu : |(u.1:ℝ)| ≤ S) (hv : |(u.2:ℝ)| ≤ S) :
    size u ≤ S := max_le hu hv

namespace Frame
variable {B : Frame p} {M J : ℝ}

structure Fits (B : Frame p) (M : ℝ) : Prop where
  first : size B.b ≤ M
  second : size B.c ≤ M

theorem fits_of_index (B : Frame p) (hj : 1 ≤ J) (hb : √p ≤ J * size B.b) :
    B.Fits (2*J*√p) := by
  refine ⟨B.short.trans ?_,?_⟩
  · exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
  · apply le_of_mul_le_mul_left _ (size_pos B.prim.nonzero)
    refine B.reduced.trans ?_
    calc
      2*(p:ℝ) = 2*√p*√p := by rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ 2*(J*size B.b)*√p := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := by ring

theorem Fits.nonneg (h : B.Fits M) : 0 ≤ M := (size_nonneg _).trans h.first

theorem Fits.row₁ (h : B.Fits M) : size B.row₁ ≤ M :=
  max_le ((size_fst B.b).trans h.first) ((size_fst B.c).trans h.second)

theorem Fits.row₂ (h : B.Fits M) : size B.row₂ ≤ M :=
  max_le ((size_snd B.b).trans h.first) ((size_snd B.c).trans h.second)

theorem Fits.pull (h : B.Fits M) (hu : size u ≤ S) : size (B.pull u) ≤ 2*S*M :=
  max_le (dot_bound hu h.first) (dot_bound hu h.second)

theorem Fits.image (h : B.Fits M) (hu : size u ≤ S) : size (B.apply u) ≤ 2*M*S :=
  max_le (dot_bound h.row₁ hu) (dot_bound h.row₂ hu)

theorem Fits.preimage [NeZero p] (h : B.Fits M) (hu : size (B.apply u) ≤ S) :
    size u ≤ 2*M*S/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have h₁ := det_bound hu h.second
  have h₂ := det_bound h.first hu
  rw [B.left_cofactor, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hp] at h₁
  rw [B.right_cofactor, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hp] at h₂
  rw [le_div_iff₀ hp, mul_comm, size, mul_max_of_nonneg _ _ hp.le]
  exact max_le (by nlinarith) h₂

end Frame

end Plane

end
end
end Complements
