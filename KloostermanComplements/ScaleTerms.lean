module

public import KloostermanComplements.ScaleCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The powers of Y in the four contributions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {r p d : ℕ} {Y : ℝ}

namespace Scales
variable (E : Scales r)

theorem power₂ (hy : 0 ≤ Y) (a : ℝ) :
    Y^(a*2) = (Y^a)^2 := by rw [Real.rpow_mul hy,Real.rpow_two]

theorem power₅ (hy : 0 ≤ Y) (a : ℝ) :
    Y^(a*5) = (Y^a)^5 := by
  simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hy a 5

theorem error_power (hy : 1 ≤ Y) {K : ℝ} (hk : K ≤ Y^(2-E.κ)) :
    20736*π*K*(E.ratio Y)^2*(E.outer Y)^2/(E.separation Y)^2 ≤
      82944*π*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  unfold outer ratio separation
  calc
    _ ≤ 20736*π*Y^(2-E.κ)*(Y^E.w)^2*(2*Y^(1+E.h))^2/(Y^(1-E.h))^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (by positivity)) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _)
    _ = 82944*π*Y^((2-E.κ)+E.w*2+(1+E.h)*2-(1-E.h)*2) := by
      rw [Real.rpow_sub h _ ((1-E.h)*2),Real.rpow_add h (_+E.w*2),Real.rpow_add h (2-E.κ),
        power₂ h.le,power₂ h.le,power₂ h.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.phase])) (by positivity)

theorem aligned_power (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) :
    parallelTerm p (E.ratio Y) ((E.ratio Y)^E.n) (E.outer Y) ≤ 995328*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  unfold parallelTerm ratio outer
  calc
    _ ≤ 248832*Y^E.w*((Y^E.w)^E.n)^5*(2*Y^(1+E.h))^2/√(Y^E.a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hl)
    _ = 995328*Y^(E.w+(E.w*E.n)*5+(1+E.h)*2-E.a*(1/2)) := by
      rw [Real.rpow_sub h,Real.rpow_add h (E.w+_), Real.rpow_add h E.w,
        power₅ h.le,Real.rpow_mul_natCast h.le,power₂ h.le,Real.sqrt_eq_rpow,
        Real.rpow_mul h.le E.a]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.aligned])) (by norm_num)

theorem independent_power (hy : 1 ≤ Y) :
    nonparallelTerm (E.ratio Y) (E.outer Y) (E.savingFactor Y) ≤
      1728 * baseCost r * Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  have hc := base_nonneg r
  calc
    _ = 1728 * baseCost r * Y^(E.w*2+(1+E.h)*2+(-(E.a*invOrder r/2))) := by
      unfold nonparallelTerm ratio outer savingFactor
      rw [Real.rpow_add h (E.w*2+_),Real.rpow_add h (E.w*2),power₂ h.le,power₂ h.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.separated])) (by positivity)

theorem omitting_power (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) :
    (r + 9*p/((E.ratio Y)^E.n)^2)*(36*(E.outer Y)^2/p) ≤ (144*r+1296)*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  have hp := (Real.rpow_pos_of_pos h E.a).trans_le hl
  have hu : 0 < E.ratio Y := by unfold ratio; positivity
  have h₁ : 144*r*(Y^(1+E.h))^2/p ≤ 144*r*Y^(2-E.σ) := by
    calc
      _ ≤ 144*r*(Y^(1+E.h))^2/Y^E.a :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ = 144*r*Y^((1+E.h)*2-E.a) := by
        rw [Real.rpow_sub h,power₂ h.le,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.blocked])) (by positivity)
  have h₂ : 1296*(Y^(1+E.h))^2/((E.ratio Y)^E.n)^2 ≤ 1296*Y^(2-E.σ) := by
    calc
      _ = 1296*Y^((1+E.h)*2-(E.w*E.n)*2) := by
        rw [Real.rpow_sub h,power₂ h.le,power₂ h.le,Real.rpow_mul_natCast h.le,
          mul_div_assoc,ratio]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.short])) (by norm_num)
  rw [add_mul (144*(r:ℝ))]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold outer
  field_simp
  ring

def constant (n r : ℕ) :=
  ((n:ℝ)+1) * (82944*π + (995328 + 1728 * baseCost r)) + (144*r+1296)

theorem constant_pos (n r : ℕ) : 0 < constant n r := by
  have h := base_nonneg r
  unfold constant
  positivity

theorem envelope_power (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) {K : ℝ} (hk : K ≤ Y^(2-E.κ)) :
    Data.envelope p r E.n (E.ratio Y) (E.outer Y) (E.separation Y)
      (E.savingFactor Y) K ≤ constant E.n r * Y^(2-E.σ) := by
  unfold Data.envelope
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (E.error_power hy hk) (add_le_add (E.aligned_power hy hl)
      (E.independent_power hy))) (by positivity : 0 ≤ (E.n:ℝ)+1))
      (E.omitting_power hy hl)).trans_eq ?_
  unfold constant
  ring

end Scales

end Plane

end
end
end Complements
