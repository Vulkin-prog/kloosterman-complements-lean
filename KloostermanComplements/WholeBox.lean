module

public import KloostermanComplements.RowBounds
public import KloostermanComplements.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Confinement on the determinant surface -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

namespace Setting
variable (w : Setting)

theorem height_x {n : ℕ} (h : n ≤ 30800) : w.x^n ≤ w.height := by
  rw [hpower];exact w.mono h

theorem upper_small : w.upper ≤ w.height*w.Y := by
  rw [upper,mul_comm]
  exact mul_le_mul_of_nonneg_right (w.height_x (by decide)) w.yp.le

theorem lower_full : w.Y/w.height ≤ w.M :=
  (div_le_div_of_nonneg_left w.yp.le (pow_pos w.xp _) (w.height_x (by decide))).trans w.mRange.1

theorem span_small : 257*w.L*w.M ≤ w.height*w.Y := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  calc
    _ ≤ w.x*w.L*(w.Y*w.x^5) := by
      have ha := w.mRange.2
      gcongr;linarith [w.big]
    _ = w.x^1030*w.Y := by unfold L;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (w.height_x (by decide)) hy.le

theorem span_large : w.Y ≤ w.L*w.M/4 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ w.Y*w.x := by gcongr;linarith [w.big]
    _ = w.x^6*w.lower := by unfold lower;field_simp
    _ ≤ _ := mul_le_mul (w.mono (by decide)) w.mRange.1 w.lower_pos.le hl.le

end Setting

variable {w : Setting} {z : Duo} {p : Packet}

theorem Linked.in_range {a : Link} (h : Linked w a) :
    |(companion w a:ℝ)| ≤ w.height*w.Y := by
  rw [abs_of_pos (by exact_mod_cast h.companion_pos)]
  exact h.companion_size.2.trans w.span_small

theorem Admits.in_range {a : Atom} (h : Admits w a) :
    |(a.m:ℝ)| ≤ w.height*w.Y := by
  rw [abs_of_pos (w.lower_pos.trans h.msize.1)]
  exact h.msize.2.trans w.upper_small

theorem Twice.in_range (h : Twice w z) :
    w.Y/(2*w.height) ≤ size (B w z) ∧ size (B w z) ≤ w.height*w.Y ∧
    size (X z) ≤ w.height*w.Y := by
  refine ⟨?_,max_le h.first.in_range h.last.in_range,max_le h.first.left.in_range h.last.left.in_range⟩
  have hh : 1 ≤ 2*w.height := by linarith [w.htwo]
  exact (div_le_self w.yp.le hh).trans (w.span_large.trans
    (h.first.companion_size.1.trans ((le_abs_self _).trans (size_fst (B w z)))))

theorem restricted_box {P : ℕ} (Q : Quad P) :
    Plane.Columns.confined (w.Y/(2*w.height)) (w.height*w.Y)
      (p.cuts w) Q (-p.D) (restriction w p) := by
  intro b x hd hn
  have he : volume (b,x) = p.D := by
    change det x b = p.D
    rw [det_swap,hd,neg_neg]
  obtain ⟨e,he,hu⟩ := support_of_ne Q he hn
  have hb : B w e.1 = b := (Prod.mk.inj hu).1
  have hx : X e.1 = x := (Prod.mk.inj hu).2
  rw [← hb,← hx]
  exact he.left.in_range

end Amplification

end
end
end Complements
