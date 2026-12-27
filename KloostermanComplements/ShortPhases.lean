module

public import KloostermanComplements.SingleAtom
public import KloostermanComplements.WindowVariation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variation of the reciprocal of a first difference -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

def reciprocal (u : ℝ) : ℂ := (additive u - 1)⁻¹

theorem short_chord (hu : |u| < 1 / 2) : |u| ≤ ‖additive u-1‖ := by
  have hr : round u = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp hu).1.le,(abs_lt.mp hu).2⟩
  have hh : 4*|u - round u| ≤ ‖additive u - 1‖ := FreeNumerator.chord u
  rw [hr,Int.cast_zero,sub_zero] at hh
  linarith [abs_nonneg u]

theorem chord_ne (h : 0 < |u|) (hu : |u| < 1/2) : additive u - 1 ≠ 0 :=
  norm_pos_iff.mp (h.trans_le (short_chord hu))

theorem reciprocal_le (h : 0 < |u|) (hu : |u| < 1/2) :
    ‖reciprocal u‖ ≤ |u|⁻¹ := by
  rw [reciprocal,norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le h (short_chord hu)

theorem reciprocal_diff (hv : 0 < |v|) (hu : |u| < 1/2)
    (h : |u-v| = |u| - |v|) :
    ‖reciprocal v - reciprocal u‖ ≤ 7 * (|v|⁻¹ - |u|⁻¹) := by
  have hm : |v| ≤ |u| := sub_nonneg.mp (h ▸ abs_nonneg (u-v))
  have hv' := hm.trans_lt hu
  have hu' := hv.trans_le hm
  have ha := chord_ne hv hv'
  have hb := chord_ne hu' hu
  have he : reciprocal v - reciprocal u =
      (additive u - additive v)/((additive u - 1)*(additive v - 1)) := by
    unfold reciprocal
    field_simp
    ring
  have hl : ‖additive u - additive v‖ ≤ 7*|u-v| := by
    refine (additive_lip u v).trans ?_
    nlinarith [Real.pi_lt_d2,abs_nonneg (u-v)]
  rw [he,norm_div,norm_mul]
  refine (div_le_div₀ ((norm_nonneg _).trans hl) hl (mul_pos hu' hv)
    (mul_le_mul (short_chord hu) (short_chord hv') (abs_nonneg _) (norm_nonneg _))).trans_eq ?_
  rw [h]
  field_simp

structure Decay (δ : ℝ) (d : ℕ → ℝ) : Prop where
  pos : 0 < δ
  lower : ∀ i, δ ≤ |d i|
  upper : ∀ i, |d i| < 1/2
  step : ∀ i, |d i - d (i+1)| = |d i| - |d (i+1)|

variable {d : ℕ → ℝ}

theorem Decay.nonzero (hd : Decay δ d) (i : ℕ) : additive (d i)-1 ≠ 0 :=
  chord_ne (hd.pos.trans_le (hd.lower i)) (hd.upper i)

theorem Decay.cost (hd : Decay δ d) (i : ℕ) : |d i|⁻¹ ≤ δ⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le hd.pos (hd.lower i)

theorem Decay.sup (hd : Decay δ d) (i : ℕ) : ‖reciprocal (d i)‖ ≤ δ⁻¹ :=
  (reciprocal_le (hd.pos.trans_le (hd.lower i)) (hd.upper i)).trans (hd.cost i)

theorem Decay.variation (hd : Decay δ d) (N : ℕ) :
    (∑ i ∈ range N, ‖reciprocal (d (i+1)) - reciprocal (d i)‖) ≤ 7 * δ⁻¹ := by
  refine (sum_le_sum fun i _ =>
    reciprocal_diff (hd.pos.trans_le (hd.lower (i+1))) (hd.upper i) (hd.step i)).trans ?_
  rw [← mul_sum,sum_range_sub (fun i => |d i|⁻¹)]
  linarith [hd.cost N, inv_nonneg.mpr (abs_nonneg (d 0))]

end Mellin

end
end
end Complements
