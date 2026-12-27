module

public import KloostermanComplements.MinorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The genuine minor stays within the short range -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {z : Duo}

theorem minor_term {y e : Link} (hy : Linked w y) (he : Linked w e) :
    |(ratio y:ℝ)*e.1.m| ≤ w.x^11*w.L*(2*w.Y*w.x^5) := by
  rw [abs_mul,abs_of_pos (w.lower_pos.trans he.left.msize.1)]
  exact mul_le_mul hy.ratio_size (Setting.high w.mRange he.left.m)
    (w.lower_pos.trans he.left.msize.1).le (le_trans (abs_nonneg _) hy.ratio_size)

theorem Twice.minor_size (h : Twice w z) :
    |(minor w z:ℝ)| ≤ w.x^23*w.L := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have he := congrArg (Int.cast (R := ℝ)) h.recover_q
  push_cast at he
  apply le_of_mul_le_mul_right _ (w.lower_pos.trans h.first.left.qsize.1)
  calc
    _ = |(w.a:ℝ)| * |(ratio z.2:ℝ)*z.1.1.m - (ratio z.1:ℝ)*z.2.1.m| := by
      rw [← abs_mul,← he,abs_mul,abs_of_pos (w.lower_pos.trans h.first.left.qsize.1)]
    _ ≤ w.x*(w.x^11*w.L*(2*w.Y*w.x^5) + w.x^11*w.L*(2*w.Y*w.x^5)) :=
      mul_le_mul w.small ((abs_sub _ _).trans
        (add_le_add (minor_term h.last.toLinked h.first.toLinked)
          (minor_term h.first.toLinked h.last.toLinked))) (abs_nonneg _) hx.le
    _ = 4*(w.x^22*w.L*w.lower) := by unfold Setting.lower;field_simp;ring
    _ ≤ w.x*(w.x^22*w.L*(z.1.1.q:ℝ)) := by
      have hq := h.first.left.qsize.1
      have ht := w.lower_pos
      gcongr;linarith [w.big]
    _ = _ := by ring

end Amplification

end
end
end Complements
