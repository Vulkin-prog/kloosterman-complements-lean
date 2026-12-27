module

public import KloostermanComplements.LiftRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the modular ambiguity at the second scale -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}
variable {r j : ℤ} {u v : ℝ}
variable {y q : ℤ}

namespace TwoSteps
variable (h : TwoSteps M Z a α f t r j u v)
include h


theorem residual_small (hy : y ∈ t) (hq : 0 < q) (hb : (q:ℝ) ≤ 1024*loss Z)
    (he : |rem (q*residual r j u v)| ≤ 72*loss Z/(Z^7*M)) :
    |(q:ℝ)*(j*rowError a α f r u y) + ((y:ℝ)-a)*rem (q*residual r j u v)| ≤ 1/2 := by
  have hm := h.mp
  have hz := h.zp
  have hd := zero_lt_one.trans_le h.loss_one
  have hi := dyad_gap (h.subset hy) h.center
  have hh : |(q:ℝ)| ≤ 1024*loss Z := by rw [abs_of_pos (by exact_mod_cast hq)];exact hb
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul ((y:ℝ)-a)]
  refine (add_le_add (mul_le_mul hh (h.amplified_error hy) (abs_nonneg _) (by positivity))
    (mul_le_mul hi he (abs_nonneg _) hm.le)).trans ?_
  unfold loss
  field_simp
  linarith [h.big,le_self_pow₀ h.zone (by decide : (2:ℕ) ≠ 0)]

theorem unwrapped (hy : y ∈ t) (hq : 0 < q) (hb : (q:ℝ) ≤ 1024*loss Z)
    (he : |rem (q*residual r j u v)| ≤ 72*loss Z/(Z^7*M)) :
    |(q:ℝ)*(j*rowError a α f r u y) + ((y:ℝ)-a)*rem (q*residual r j u v)| ≤
      q*(800*Z^2/M) := by
  have hh := (h.second hy).mul q
  rw [abs_of_pos (by exact_mod_cast hq : 0 < (q:ℝ))] at hh
  have ht := hh.sub (Near.int ((y-a)*round (q*residual r j u v)))
  exact (ht.change (by unfold rem;push_cast;ring) (le_of_eq (add_zero _))).small
    (h.residual_small hy hq hb he)

theorem normalized (hy : y ∈ t) (hq : 0 < q) (hb : (q:ℝ) ≤ 1024*loss Z)
    (he : |rem (q*residual r j u v)| ≤ 72*loss Z/(Z^7*M)) :
    |rowError a α f r u y + ((y:ℝ)-a)*(rem (q*residual r j u v)/(q*j))| ≤
      320000*Z^11/M^2 := by
  have hz := h.zp
  have hm := h.mp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hj := (show 0 < M/(400*Z^9) by positivity).trans_le h.long
  have hn := abs_pos.mp hj
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (mul_ne_zero hq'.ne' hn))
  rw [← abs_mul,mul_add,mul_assoc (q:ℝ),show
    (q:ℝ)*j*(((y:ℝ)-a)*(rem (q*residual r j u v)/(q*j))) =
    ((y:ℝ)-a)*rem (q*residual r j u v) by field_simp]
  refine (h.unwrapped hy hq hb he).trans ?_
  rw [abs_mul,abs_of_pos hq']
  exact (le_of_eq (by field_simp;ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.long hq'.le) (by positivity))

theorem affine :
    ∃ l m : ℝ, ∀ y ∈ t, Near (r*f y - (l*y+m)) (320000*Z^11/M^2) := by
  obtain ⟨q,hq,hb,he⟩ := h.small_residual
  let c := u+rem (q*residual r j u v)/(q*j)
  refine ⟨-c,r*α+a*c,?_⟩
  intro y hy
  refine ⟨round (r*(f y-α)+((y:ℝ)-a)*u),?_⟩
  have ht := h.normalized hy hq hb he
  unfold c
  unfold rowError rem at ht
  unfold rem
  convert ht using 2
  ring

end TwoSteps

end Rows

end
end
end Complements
