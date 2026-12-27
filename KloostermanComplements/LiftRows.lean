module

public import KloostermanComplements.TwoSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small real error and the residual affine recurrence -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

def rem (x : ℝ) : ℝ := x-round x

def rowError (a : ℤ) (α : ℝ) (f : ℤ → ℝ) (r : ℤ) (u : ℝ) (y : ℤ) :=
  rem (r*(f y-α)+((y:ℝ)-a)*u)

def residual (r j : ℤ) (u v : ℝ) := r*v-j*u

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}
variable {r j : ℤ} {u v : ℝ}
variable {y q : ℤ}

namespace TwoSteps
variable (h : TwoSteps M Z a α f t r j u v)
include h


theorem error (hy : y ∈ t) : |rowError a α f r u y| ≤ 2*Z/M := near_iff.mp (h.first y hy)

theorem second (hy : y ∈ t) :
    Near (j*rowError a α f r u y+((y:ℝ)-a)*residual r j u v) (800*Z^2/M) := by
  have he := (h.last y hy).mul_le r h.short
  let k := round (r*(f y-α)+((y:ℝ)-a)*u)
  exact (he.sub (Near.int (j*k))).change
    (by unfold residual rowError rem;unfold k;push_cast;ring) (le_of_eq (by ring))

theorem amplified_error (hy : y ∈ t) : |j*rowError a α f r u y| ≤ 2/Z^7 := by
  have hz := h.zp
  have hm := h.mp
  rw [abs_mul]
  exact (mul_le_mul h.upper (h.error hy) (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem linear_hit (hy : y ∈ t) :
    Hits M (residual r j u v) (-a*residual r j u v) (3/Z^7) y := by
  have hz := h.zp
  have hm := h.mp
  refine ⟨dyad_abs h.mone (h.subset hy),?_⟩
  have he := (h.second hy).sub (Near.abs (h.amplified_error hy))
  refine he.change (by ring) ?_
  have hu : 800*Z^2/M ≤ 1/Z^7 := by
    rw [div_le_div_iff₀ hm (by positivity)]
    exact le_trans (le_of_eq (by ring)) ((h.top (k := 9) (by decide)
      (C := 800) (by norm_num)).trans_eq (one_mul M).symm)
  exact (add_le_add_left hu _).trans_eq (by ring)

theorem small_residual :
    ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ 1024*loss Z ∧
      |rem (q*residual r j u v)| ≤ 72*loss Z/(Z^7*M) := by
  have hz := h.zp
  have hm := h.mp
  have dp := zero_lt_one.trans_le h.loss_one
  have hd : 12*loss Z ≤ M := by
    rw [loss,← mul_assoc];exact h.top (by decide) (by norm_num)
  have he : 4096*loss Z*(3/Z^7) ≤ 1 := by
    unfold loss
    field_simp
    linarith [h.big,h.zone,le_self_pow₀ h.zone (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨q,hq,hb,hr⟩ := linear_return dp hd he h.count (fun _ hy => h.linear_hit hy)
  exact ⟨q,hq,hb,(near_iff.mp hr).trans_eq (by ring)⟩

end TwoSteps

end Rows

end
end
end Complements
