module

public import KloostermanComplements.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The field and boundary terms at a power sized prime -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {r p d : ℕ} {Y : ℝ}

namespace Scales
variable (E : Scales r)

def factorCost (r : ℕ) := (6*2^r:ℝ) ^ invOrder r

def baseCost (r : ℕ) := √(9*factorCost r + 49152*r)

def savingFactor (Y : ℝ) := baseCost r * Y^(-(E.a*invOrder r/2))

theorem base_nonneg (r : ℕ) : 0 ≤ baseCost r := Real.sqrt_nonneg _

theorem saving_nonneg (hy : 0 ≤ Y) : 0 ≤ E.savingFactor Y :=
  mul_nonneg (base_nonneg r) (Real.rpow_nonneg hy _)

theorem field_bound (hy : 1 ≤ Y) (hp : Y^E.a ≤ (p:ℝ)) :
    cubeBound p r ≤ factorCost r * Y^(-(E.a*invOrder r)) := by
  have hy' : 0 < Y := by linarith
  rw [cubeBound_eq, factorCost,← mul_neg,Real.rpow_mul hy'.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hp (neg_nonpos.mpr (invOrder_pos r).le))
    (by positivity)

theorem edge_bound (hy : 1 ≤ Y) (hp : (p:ℝ) ≤ 64*Y^E.a) (hd : (d:ℝ) ≤ Y^E.b) :
    24*r*d*Y^(1/12:ℝ)*(p:ℝ)^2/E.outer Y ≤ 49152*r*Y^(-(E.a*invOrder r)) := by
  have hy' : 0 < Y := by linarith
  unfold outer
  calc
    _ ≤ 24*r*Y^E.b*Y^(1/12:ℝ)*(64*Y^E.a)^2/(2*Y^(1+E.h)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
          (by positivity)) (by positivity)) (pow_le_pow_left₀ (by positivity) hp _)
            (by positivity) (by positivity)) (by positivity)
    _ = 49152*r * Y^(E.b+1/12+E.a*2-(1+E.h)) := by
      rw [Real.rpow_sub hy',Real.rpow_add hy' (E.b+1/12),Real.rpow_add hy' E.b,
        Real.rpow_mul hy'.le,Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.shift])) (by positivity)

theorem saving_ok (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) (hu : (p:ℝ) ≤ 64*Y^E.a)
    (hd : (d:ℝ) ≤ Y^E.b) :
    9*cubeBound p r + 24*r*d*Y^(1/12:ℝ)*(p:ℝ)^2/E.outer Y ≤ E.savingFactor Y ^ 2 := by
  have hy' : 0 < Y := by linarith
  have hc : 0 ≤ factorCost r := by unfold factorCost; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (E.field_bound hy hl) (by norm_num : (0:ℝ) ≤ 9))
    (E.edge_bound hy hu hd)).trans_eq ?_
  rw [savingFactor,mul_pow,baseCost,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hy'.le]
  push_cast
  rw [show -(E.a*invOrder r/2)*2 = -(E.a*invOrder r) by ring]
  ring

end Scales

end Plane

end
end
end Complements
