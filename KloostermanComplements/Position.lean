module

public import KloostermanComplements.Lift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single phase for both positions in Proposition 2.1 -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {v w w' β : ℤ × ℤ} {D d k : ℤ}

def additive (u : ℝ) : ℂ := Complex.exp (u * (2 * Real.pi * Complex.I))

theorem additive_period (u : ℝ) (z : ℤ) : additive (u+z) = additive u := by
  rw [additive,additive,Complex.ofReal_add,Complex.ofReal_intCast,add_mul,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def position (l v w : ℤ × ℤ) := ((dot l w : ℤ):ℝ) / (dot l v : ℤ)

def liftPhase (k d : ℤ) (l v w : ℤ × ℤ) :=
  additive ((k:ℝ) / d * position l v w)

theorem position_shift {l : ℤ × ℤ} (h : dot l v ≠ 0) (w : ℤ × ℤ) (z : ℤ) :
    position l v (shift w v z) = position l v w + z := by
  rw [position,position,shift_eval,Int.cast_add,Int.cast_mul,add_div,
    mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr h)]

/-- A nonvanishing integral functional covers either coordinate as well as the
orthogonal projection. The determinant and frequency need no size bounds here. -/
theorem phase_independent {l : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hd : d ≠ 0)
    (hl : dot l v ≠ 0) (h : liftAt v β D d w) (h' : liftAt v β D d w') (k : ℤ) :
    liftPhase k d l v w' = liftPhase k d l v w := by
  obtain ⟨z,rfl⟩ := lift_progression hv h h'
  rw [liftPhase,liftPhase,position_shift hl,mul_add,Int.cast_mul,
    ← mul_assoc ((k:ℝ)/d),div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hd),
    ← Int.cast_mul,additive_period]

theorem dot_self_pos (hv : IsCoprime v.1 v.2) : 0 < dot v v := by
  rw [dot,← sq,← sq]
  rcases hv.ne_zero_or_ne_zero with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem projection_independent (hv : IsCoprime v.1 v.2) (hd : d ≠ 0)
    (h : liftAt v β D d w) (h' : liftAt v β D d w') (k : ℤ) :
    liftPhase k d v v w' = liftPhase k d v v w :=
  phase_independent hv hd (dot_self_pos hv).ne' h h' k

theorem coordinate_position (v w : ℤ × ℤ) :
    position (1,0) v w = (w.1:ℝ) / v.1 ∧ position (0,1) v w = (w.2:ℝ) / v.2 := by
  simp [position,dot]

theorem inverse_coordinate {q n : ℤ} (h : det (q,n) w = -1) :
    n*w.1 ≡ 1 [ZMOD q] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-w.2,?_⟩
  simp only [det] at h
  linarith

end
end
end Complements
