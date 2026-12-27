module

public import KloostermanComplements.QuadraticLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous recurrence with seventh powers in all three bounds -/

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


theorem simultaneous :
    ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ 10^16*D^7 ∧
      Near (q*l) (10^16*D^7*w/M^2) ∧ Near (q*u) (10^16*D^7*w/M) := by
  have hd := h.dp
  have hm := h.mp
  have hw := h.nonneg
  have ha : 12*D ≤ M := by
    linarith [h.large,le_self_pow₀ h.density (by decide : (4:ℕ) ≠ 0)]
  have he : 4096*D*(10^13*D^6*w) ≤ 1 := by
    linarith [h.narrow,show 0 ≤ D^7*w by positivity]
  obtain ⟨r,hr,hb,hl⟩ := h.leading
  obtain ⟨j,hj,hj',hu⟩ := linear_return hd ha he h.count (fun _ hi => h.affine_hits hr hb hl hi)
  have ht := hl.mul_le j (v := 1024*D) (by rw [abs_of_pos (by exact_mod_cast hj)];exact hj')
  refine ⟨j*r,by positivity,?_,ht.change (by push_cast;ring) ?_,hu.change (by push_cast;ring) ?_⟩
  · rw [Int.cast_mul]
    have hh := mul_le_mul hj' hb (by exact_mod_cast hr.le) (by positivity)
    linarith [show 0 < D^7 by positivity]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ D^7*w by positivity]) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ D^7*w by positivity]) hm.le

end QuadHits

end Rows

end
end
end Complements
