module

public import KloostermanComplements.QuadraticRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common approximation to the leading coefficient -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M D w l u v : ℝ} {a b j r : ℤ} {s : Finset ℤ}

namespace QuadHits
variable (h : QuadHits M D w l u v s)
include h


theorem leading :
    ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ 2*10^12*D^6 ∧ Near (q*l) (10^9*D^6*w/M^2) := by
  have hd := h.dp
  have hm := h.mp
  have hw := h.nonneg
  have ha : 12*(10^5*D^4) ≤ M := by linarith [h.large,show 0 < D^4 by positivity]
  have hb : 4096*(10^5*D^4)*(288*D^2*w/M) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.density (by decide : 6 ≤ 7)) hw
    linarith [h.narrow,h.one,show 0 ≤ D^6*w by positivity]
  obtain ⟨r,hr,hr',t,ht,he⟩ := h.common_r
  obtain ⟨j,hj,hj',hh⟩ := linear_return (by positivity) ha hb ht he
  refine ⟨j*(2*r),by positivity,?_,hh.change (by push_cast;ring) ?_⟩
  · push_cast
    have hu := mul_le_mul hj' hr' (by exact_mod_cast hr.le) (by positivity)
    linarith [show 0 < D^6 by positivity]
  · field_simp
    norm_num
    linarith

theorem affine_hits (hr : 0 < r) (hb : (r:ℝ) ≤ 2*10^12*D^6)
    (he : Near (r*l) (10^9*D^6*w/M^2)) (ha : a ∈ s) :
    Hits M (r*u) (r*v) (10^13*D^6*w) a := by
  have hm := h.mp
  have hw := h.nonneg
  have hd := h.dp
  have hl := dyad_abs h.one (h.subset ha)
  have ht := he.mul_le (a^2) (v := (2*M)^2) (by
    rw [Int.cast_pow,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hl _)
  have hh := (h.near _ ha).mul_le r (v := 2*10^12*D^6)
    (by rw [abs_of_pos (by exact_mod_cast hr)];exact hb)
  refine ⟨hl,(hh.sub ht).change (by push_cast;ring) ?_⟩
  rw [show (2*M)^2*(10^9*D^6*w/M^2) = 4*10^9*D^6*w by field_simp;ring]
  linarith [show 0 ≤ D^6*w by positivity]

end QuadHits

end Rows

end
end
end Complements
