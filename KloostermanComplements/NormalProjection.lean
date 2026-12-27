module

public import KloostermanComplements.GridCells
public import KloostermanComplements.ColumnBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Replacing the complement in a boundary form by its orthogonal projection -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {v w b : Point} {L S R H δ : ℝ} {D : ℤ}

theorem projected_bound (hv : v ≠ 0) (hl : 0 < L) (hlv : L ≤ size v) (hw : size w ≤ R) :
    |position v v w| ≤ 2*R/L := by
  have hp := size_pos hv
  have hn := (sq_pos_of_pos hp).trans_le (size_sq_le v)
  have hr := (size_nonneg _).trans hw
  rw [position,abs_div,abs_of_pos hn]
  calc
    _ ≤ 2 * size v * R / size v ^ 2 :=
      (div_le_div_of_nonneg_right (dot_bound le_rfl hw) hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (size_sq_le v))
    _ = 2*R/size v := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl hlv

theorem transverse (hv : v ≠ 0) (b w : Point) :
    ((dot b w:ℤ):ℝ) - position v v w * ((dot b v:ℤ):ℝ) =
      ((det v b:ℤ):ℝ)*((det v w:ℤ):ℝ) / (dot v v:ℤ) := by
  have hn := (sq_pos_of_pos (size_pos hv)).trans_le (size_sq_le v)
  unfold position
  field_simp
  simp only [dot,det]
  push_cast
  ring

theorem transverse_bound (hv : v ≠ 0) (hl : 0 < L) (hlv : L ≤ size v)
    (hb : size b ≤ H) (hw : det v w = D) :
    |((dot b w:ℤ):ℝ) - position v v w * ((dot b v:ℤ):ℝ)| ≤ 2*H*|(D:ℝ)|/L := by
  have hp := size_pos hv
  have hn := (sq_pos_of_pos hp).trans_le (size_sq_le v)
  have hh := (size_nonneg _).trans hb
  rw [transverse hv,hw,abs_div,abs_mul,abs_of_pos hn]
  calc
    _ ≤ 2*size v*H*|(D:ℝ)|/size v^2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (det_bound le_rfl hb)
        (abs_nonneg _)) hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (size_sq_le v))
    _ = 2*H*|(D:ℝ)|/size v := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl hlv

variable {d T : ℕ} [NeZero d] [NeZero T]

def level (d : ℕ) (v w : Point) := position v v w / d

def lift (d : ℕ) (v w : Point) (m : ℤ) := shift w v ((d:ℤ)*m)

def sample (d : ℕ) (v w : Point) (c : Cell T) :=
  lift d v w (nearest c (level d v w))

theorem lifted_level (hv : primitive v) (w : Point) (m : ℤ) :
    level d v (lift d v w m) = level d v w + m := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [level,lift,position_shift (dot_self_pos hv).ne',Int.cast_mul,Int.cast_natCast,level,
    add_div,mul_div_cancel_left₀ _ hd]

theorem lift_inj (hv : primitive v) (w : Point) :
    Function.Injective (lift d v w) := by
  intro i j he
  have h := congrArg (level d v) he
  rw [lifted_level hv,lifted_level hv,add_right_inj] at h
  exact_mod_cast h

omit [NeZero T] in
theorem sample_error (hv : primitive v) (w : Point) (c : Cell T) :
    position v v (sample d v w c) - d*center c =
      d * residual c.2 (level d v w) := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [← residual_eq,← lifted_level hv,sample,mul_sub]
  unfold level
  rw [mul_div_cancel₀ _ hd]

omit [NeZero T] in
theorem replacement (hv : primitive v) (hl : 0 < L) (hlv : L ≤ size v)
    (hs : size v ≤ S) (hb : size b ≤ H) (hw : det v w = D)
    {c : Cell T} (he : |residual c.2 (level d v w)| ≤ δ) :
    |((dot b (sample d v w c):ℤ):ℝ) - d * center c * ((dot b v:ℤ):ℝ)| ≤
      2*H*|(D:ℝ)|/L + d*δ*(2*H*S) := by
  have hi : det v (sample d v w c) = D := (shift_det _ _ _).trans hw
  have hh := transverse_bound hv.nonzero hl hlv hb hi
  refine (abs_sub_le _ (position v v (sample d v w c) * ((dot b v:ℤ):ℝ)) _).trans
    (add_le_add hh ?_)
  rw [← sub_mul,sample_error hv,abs_mul,abs_mul,Nat.abs_cast]
  have hp := (abs_nonneg _).trans he
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) (dot_bound hb hs)
    (abs_nonneg _) (by positivity)

end Columns

end Plane

end
end
end Complements
