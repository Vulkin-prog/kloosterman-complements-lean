module

public import KloostermanComplements.ColumnData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power estimates for the boundary and the nonzero frequencies -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def rate (Y U : ℝ) := Y^2/U^7

theorem rate_nonneg (hu : 0 < U) (Y : ℝ) : 0 ≤ rate Y U := by unfold rate;positivity

theorem rate_ratio {X : ℝ} (Y : ℝ) {m : ℕ} (hu : 0 < U) (hx : X ≤ U^m) :
    X * Y^2 / U^(m+7) ≤ rate Y U := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    (by positivity)).trans_eq ?_
  rw [rate,pow_add,mul_div_mul_left _ _ (by positivity)]

namespace Tier
variable (b : Tier Y H U h d)
include b

theorem paid (m n : ℕ) (h₁ : 2*m+2 ≤ n) : H^m * d ≤ U^n := calc
  _ ≤ (U^2)^m * U^2 :=
    mul_le_mul (pow_le_pow_left₀ b.hpos.le b.cap _) (b.dsmall.trans b.cap)
      b.dpositive.le (by positivity)
  _ = U^(2*m+2) := by rw [pow_add,pow_mul]
  _ ≤ _ := pow_le_pow_right₀ b.one h₁

theorem band_sum (ht : 0 < (T:ℝ)) :
    (d:ℝ)^2 * (bandCost (H*Y/h) (Y/U^32) (span H h d) (labels H U T d) T / T)
      ≤ 648 * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have ht₁ := rate_ratio Y b.upos (b.paid 3 25 (by decide))
  have ht₂ := rate_ratio Y b.upos (b.paid 5 25 (by decide))
  calc
    _ = 216 * (H^3*d*Y^2/U^32) + 432 * (H^5*d*Y^2/U^32) / (h:ℝ)^2 := by
      unfold bandCost span labels
      field_simp
      ring
    _ ≤ 216 * rate Y U + 432 * rate Y U := by
      have hh' : 1 ≤ (h:ℝ)^2 := one_le_pow₀ b.first
      exact add_le_add (mul_le_mul_of_nonneg_left ht₁ (by norm_num))
        ((div_le_self (by positivity) hh').trans (mul_le_mul_of_nonneg_left ht₂ (by norm_num)))
    _ = _ := by ring

theorem distant_sum (ht : U^192 ≤ (T:ℝ)) :
    (d:ℝ)^2 * (3*span H h d*T*remote (H*Y/h) (1/U^64) T) ≤ 216 * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have ht' : 0 < (T:ℝ) := (by positivity : 0 < U^192).trans_le ht
  have hh' : U^192 ≤ (T:ℝ)*h := ht.trans (le_mul_of_one_le_right ht'.le b.first)
  calc
    _ = 216*(H^4*d*Y^2*U^128/(T*h:ℝ)) := by
      unfold span remote
      field_simp
      ring
    _ ≤ 216*(H^4*d*Y^2*U^128/U^192) := by gcongr
    _ = 216*(H^4*d*Y^2/U^(57+7)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ratio Y b.upos (b.paid 4 57 (by decide))) (by norm_num)

theorem modes_sum (hc : 0 < C) (ht : (T:ℝ) ≤ 2*U^192) :
    (d:ℝ)^2 * (3*span H h d*T*(C*Y^(2-rho 4))) ≤
      48*C * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have he : Y^(2-rho 4) ≤ Y^2/U^512 := by
    rw [Real.rpow_sub hY,Real.rpow_two]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) b.room
  have hx : H^2*d*h*U^192 ≤ U^505 := calc
    _ ≤ U^6*U^2*U^192 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (b.paid 2 6 (by decide)) (b.hsmall.trans b.cap)
        hh.le (by positivity)) (by positivity)
    _ = U^200 := by ring
    _ ≤ _ := pow_le_pow_right₀ b.one (by decide)
  calc
    _ = 24 * C * (H^2*d*h*T*Y^(2-rho 4)) := by unfold span;field_simp;ring
    _ ≤ 24 * C * (H^2*d*h*(2*U^192)*(Y^2/U^512)) := by gcongr
    _ = 48*C * (H^2*d*h*U^192*Y^2/U^(505+7)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ratio Y b.upos hx) (by positivity)

end Tier

end Columns

end Plane

end
end
end Complements
