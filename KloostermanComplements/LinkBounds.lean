module

public import KloostermanComplements.Retained
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the unreduced difference and the second column -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {e y : Link}

theorem Setting.high {w : Setting} {M : ℝ} {a : ℤ} (hb : balanced w.Y w.x M)
    (ha : a ∈ dyad M) : (a:ℝ) ≤ 2*w.Y*w.x^5 :=
  (mem_dyad.mp ha).2.trans ((mul_le_mul_of_nonneg_left hb.2 (by norm_num)).trans_eq (by ring))

theorem Setting.span_le {w : Setting} {M : ℝ} (hb : balanced w.Y w.x M) :
    M ≤ w.lower * w.x^10 := by
  have hx := w.xp
  exact hb.2.trans_eq (by unfold lower;field_simp)

namespace Admits
variable {a : Atom} (ha : Admits w a)
include ha

theorem prod_bound :
    0 < (a.q:ℝ)*a.p ∧ (a.q:ℝ)*a.p ≤ 128*w.Y*w.x^5*w.L := by
  have hq := w.lower_pos.trans ha.qsize.1
  have hp := w.Lpos.trans ha.psize.1
  exact ⟨by positivity,(mul_le_mul (Setting.high w.qRange ha.q) ha.psize.2 hp.le
    (by have := w.yp;have := w.xp;positivity)).trans_eq (by ring)⟩

end Admits

namespace Linked
variable (h : Linked w e)
include h

theorem diff_size : |(productDiff e:ℝ)| ≤ 128*w.Y*w.x^5*w.L := by
  rw [productDiff,Int.cast_sub,Int.cast_mul,Int.cast_mul,abs_le]
  obtain ⟨ha,hb⟩ := h.left.prod_bound
  obtain ⟨hc,hd⟩ := h.right.prod_bound
  constructor <;> linarith

theorem ratio_size : |(ratio e:ℝ)| ≤ w.x^11*w.L := by
  have hn := w.lower_pos.trans h.left.nsize.1
  have hl := w.Lpos
  have hx := w.xp
  have hy := w.yp
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = |(productDiff e:ℝ)| := by
      conv_lhs => rhs;rw [← abs_of_pos hn]
      rw [← abs_mul,← Int.cast_mul,h.identity,productDiff]
    _ ≤ 128*w.Y*w.x^5*w.L := h.diff_size
    _ ≤ w.x*w.Y*w.x^5*w.L := by gcongr;linarith [w.big]
    _ = w.x^11*w.L*w.lower := by unfold Setting.lower;field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.left.nsize.1.le (by positivity)

theorem product_error : |(w.a:ℝ)*(ratio e:ℝ)| ≤ w.Q*w.L*w.M/2 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  have hq := w.lower_pos.trans_le w.qRange.1
  have hk : 2*w.x^12 ≤ w.Q*w.M := calc
    _ ≤ w.x*w.x^12 := mul_le_mul_of_nonneg_right w.two (by positivity)
    _ = w.x^12*w.x := by ring
    _ ≤ _ := mul_le_mul ((w.lower_le (by decide : 12+5 ≤ (1000000:ℕ))).trans w.qRange.1)
      (by have ht := w.lower_le (by decide : 2+5 ≤ (1000000:ℕ))
          exact ((w.xpow (by decide : 0 < (2:ℕ))).trans ht).trans w.mRange.1) hx.le hq.le
  rw [abs_mul]
  refine (mul_le_mul w.small h.ratio_size (abs_nonneg _) hx.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right hk hl.le]

theorem companion_size :
    w.L*w.M/4 ≤ (companion w e:ℝ) ∧ (companion w e:ℝ) ≤ 257*w.L*w.M := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  have hq := w.lower_pos.trans_le w.qRange.1
  obtain ⟨ha,hb⟩ := abs_le.mp h.product_error
  have he := congrArg (fun z : ℤ => (z:ℝ)) h.second_identity
  push_cast at he
  have hq' := w.lower_pos.trans h.left.qsize.1
  have hm' := w.lower_pos.trans h.left.msize.1
  have hp' := hl.trans h.right.psize.1
  have hQ := w.lower_pos.trans h.right.qsize.1
  obtain ⟨hc,hd⟩ := mem_dyad.mp h.right.q
  obtain ⟨hf,hg⟩ := mem_dyad.mp h.left.m
  obtain ⟨hi,hj⟩ := h.right.psize
  obtain ⟨hk,hn⟩ := mem_dyad.mp h.left.q
  have h₁ : w.Q*w.L*w.M ≤ (e.2.q:ℝ)*e.2.p*e.1.m := by gcongr
  have h₂ : (e.2.q:ℝ)*e.2.p*e.1.m ≤ (2*w.Q)*(64*w.L)*(2*w.M) := by gcongr
  constructor
  · apply le_of_mul_le_mul_left _ hq'
    linarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hl.le hm.le)]
  apply le_of_mul_le_mul_left _ hq'
  linarith [mul_le_mul_of_nonneg_right hk.le (mul_nonneg hl.le hm.le)]

theorem companion_pos : 0 < companion w e := by
  have hm := w.lower_pos.trans_le w.mRange.1
  have hl := w.Lpos
  exact_mod_cast lt_of_lt_of_le (by positivity : 0 < w.L*w.M/4) h.companion_size.1

theorem short_difference {a : ℤ} (ha : a ∈ dyad w.M) :
    |(e.1.p:ℝ)*a-(companion w e:ℝ)| ≤ 385*w.L*w.M := by
  have hp := w.Lpos.trans h.left.psize.1
  have hm := w.lower_pos.trans (w.bounds w.mRange ha).1
  have hb : (0:ℝ) < companion w e := by exact_mod_cast h.companion_pos
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos hp hm),abs_of_pos hb]
  have he := mul_le_mul h.left.psize.2 (mem_dyad.mp ha).2 hm.le (by have := w.Lpos;positivity)
  linarith [h.companion_size.2]

theorem offset_size : |(offset w e:ℝ)| ≤ w.x^22*w.L^2 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  have hq := w.lower_pos.trans_le w.qRange.1
  have hu := w.lower_pos
  have ht := hu.trans h.right.qsize.1
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = |(ratio e:ℝ)*((e.1.p:ℝ)*e.2.m-(companion w e:ℝ))| := by
      conv_lhs => lhs;rw [← abs_of_pos ht]
      rw [← abs_mul,← Int.cast_mul,← h.offset_identity]
      push_cast
      rfl
    _ ≤ w.x^11*w.L*(385*w.L*w.M) := by
      rw [abs_mul]
      exact mul_le_mul h.ratio_size (h.short_difference h.right.m) (abs_nonneg _) (by positivity)
    _ ≤ w.x^11*w.L*(w.x*w.L*(w.lower*w.x^10)) := by
      have hh := Setting.span_le w.mRange
      gcongr;linarith [w.big]
    _ = w.lower*(w.x^22*w.L^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.right.qsize.1.le (by positivity)

end Linked

end Amplification

end
end
end Complements
