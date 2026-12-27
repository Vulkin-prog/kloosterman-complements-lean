module

public import KloostermanComplements.TentWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded projections onto shifted small windows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
variable {r b : ℝ} {a : ℤ} {V : ZMod p → ℂ}

def project (r b : ℝ) (a : ℤ) (V : ZMod p → ℂ) (x : ZMod p) :=
  ∑ y : ZMod p, ((weight (order p r) y:ℂ)*star (wave (center p b) y)) *
    V (x+(a:ZMod p)*y)

theorem project_unit (hw : Width p r) (hv : UnitBound V) :
    UnitBound (project r b a V) := by
  intro x
  refine (norm_sum_le_of_le _ ?_).trans_eq hw.mass
  intro y _
  rw [norm_mul,norm_mul,norm_star,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nn ..)]
  exact mul_le_of_le_one_right (weight_nn ..) (hv _)

theorem ft_project (r b : ℝ) (a : ℤ) (V : ZMod p → ℂ) (ξ : ZMod p) :
    ft (project r b a V) ξ = (mask r b ((a:ZMod p)*ξ):ℂ)*ft V ξ := by
  unfold project mask
  rw [ft_sum _ (fun y x => ((weight (order p r) y:ℂ)*star (wave (center p b) y)) *
    V (x+(a:ZMod p)*y)),← tent_expansion,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [ft_mul _ (fun x => V (x+(a:ZMod p)*y)),ft_shift,wave_scale,wave_sub]
  ring

theorem project_support (hw : Width p r) {ξ : ZMod p} (hh : ft (project r b a V) ξ ≠ 0) :
    Near (a*frac ξ-b) (2*r) ∧ ft V ξ ≠ 0 := by
  rw [ft_project] at hh
  refine ⟨(move_near (mod_mul a ξ) b).mp (mask_support hw ?_),right_ne_zero_of_mul hh⟩
  exact fun h => hh (by rw [h,Complex.ofReal_zero,zero_mul])

theorem mask_upper (hw : Width p r) (b : ℝ) (ξ : ZMod p) : mask r b ξ ≤ 1 := by
  have he := tent_expansion (order p r) (ξ-center p b)
  rw [← show mask r b ξ = tent (order p r) (ξ-center p b) from rfl] at he
  rw [← abs_of_nonneg (mask_nn r b ξ),← Real.norm_eq_abs,← Complex.norm_real,← he]
  refine (norm_sum_le_of_le _ ?_).trans_eq hw.mass
  intro y _
  rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn ..)]

theorem project_le (hw : Width p r) (b : ℝ) (a : ℤ) (V : ZMod p → ℂ) (ξ : ZMod p) :
    ‖ft (project r b a V) ξ‖ ≤ ‖ft V ξ‖ := by
  rw [ft_project,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mask_nn ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_upper hw _ _)

def captured (r b : ℝ) (a : ℤ) (V : ZMod p → ℂ) :=
  ∑ ξ, mask r b ((a:ZMod p)*ξ) * ‖ft V ξ‖^2

theorem captured_nn (r b : ℝ) (a : ℤ) (V : ZMod p → ℂ) : 0 ≤ captured r b a V :=
  sum_nonneg fun _ _ => mul_nonneg (mask_nn ..) (sq_nonneg _)

theorem project_correlation (r b : ℝ) (a : ℤ) (V : ZMod p → ℂ) :
    (𝔼 x, project r b a V x*star (V x)) = (captured r b a V:ℂ) := by
  rw [pairing,captured,Complex.ofReal_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [ft_project,mul_assoc,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
  rfl

theorem capture (hw : Width p r) (b : ℝ) (a : ℤ) (V : ZMod p → ℂ)
    {s : Finset (ZMod p)} (h : ∀ ξ ∈ s, Near (a*frac ξ-b) r) :
    ∑ ξ ∈ s, ‖ft V ξ‖^2 ≤ 6*captured r b a V := by
  unfold captured
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun ξ _ _ => mul_nonneg (by norm_num) (mul_nonneg (mask_nn ..) (sq_nonneg _))))
  intro ξ hξ
  have ht := mask_lower hw ((move_near (mod_mul a ξ) b).mpr (h ξ hξ))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

end Spectrum

end
end
end Complements
