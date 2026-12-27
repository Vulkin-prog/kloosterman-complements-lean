module

public import KloostermanComplements.LogCube
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variation of the twisted smooth weight including the cyclic endpoint -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks

variable {h k z : ZMod p}

theorem val_next (hv : Interior A K V) (hz : V z ≠ 0) :
    (z+1).val = z.val+1 := by
  have hp := NeZero.pos p
  have ha := zero_lt_one.trans_le hv.scale
  have h : 0 < (z.val:ℝ) := lt_of_lt_of_le (by positivity) (hv.left z hz)
  have := Nat.cast_pos.mp h
  have hc := hv.support z hz
  have ht : z.val+1 < p := by omega
  simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using
    (ZMod.val_cast_of_lt ht)

theorem log_one_step (hp : 0 < q) (ha : 1 ≤ A) (hx : q/A ≤ x) :
    |log (x+1) - log x| ≤ A/q := by
  have ha' := zero_lt_one.trans_le ha
  have hx' := (div_pos hp ha').trans_le hx
  have hh : 0 < x+1 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx' (by linarith))),
    ← Real.log_div hh.ne' hx'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hh hx')).trans ?_
  have hi : (x+1)/x-1 = 1/x := by field_simp;ring
  rw [hi]
  simpa only [one_div,inv_div] using one_div_le_one_div_of_le (div_pos hp ha') hx

theorem twist_step (hv : Interior A K V) (t : ℝ) (z : ZMod p) :
    ‖twist t V (z+1)-twist t V z‖ ≤ ‖V (z+1)-V z‖ + 7* |t| *A/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ha := zero_lt_one.trans_le hv.scale
  by_cases hz : V z = 0
  · rw [show twist t V z = 0 by rw [twist,hz,zero_mul],sub_zero,norm_twist,hz,sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  have he : twist t V (z+1)-twist t V z =
      (V (z+1)-V z)*additive (t*log (z+1).val) +
      V z * (additive (t*log (z+1).val)-additive (t*log z.val)) := by unfold twist;ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,additive_norm,mul_one]
  refine add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (hv.unit z)).trans
    ((additive_lip _ _).trans ?_))
  rw [val_next hv hz,Nat.cast_add,Nat.cast_one,← mul_sub,abs_mul]
  have hi := log_one_step hp hv.scale (hv.left _ hz)
  refine (mul_le_mul (by linarith [Real.pi_lt_d2] : 2*π ≤ 7)
    (mul_le_mul_of_nonneg_left hi (abs_nonneg t)) (by positivity) (by norm_num)).trans_eq ?_
  ring

theorem twist_jump (hv : Interior A K V) (t : ℝ) :
    jump (twist t V) ≤ K+7* |t| *A := by
  have hp := NeZero.pos p
  refine (sum_le_sum fun z _ => twist_step hv t z).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact add_le_add hv.variation (le_of_eq (by field_simp))

theorem twist_short (hv : Interior A K V) (t : ℝ) :
    Short (K+7* |t| *A) (twist t V) := by
  refine ⟨twist_unit hv.unit t,fun z hz => hv.support z ?_,twist_jump hv t⟩
  exact left_ne_zero_of_mul hz

theorem high_power {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hd : d ∣ p) (hχ : χ.IsPrimitive) (hv : Interior A K V)
    (ht : 4* |t| *A^3 < p) (Z : ℝ) (hz : 1 ≤ Z) (h : Z ≤ d ∨ Z ≤ |t|) :
    gowersNorm 3 (mixedWeight hd (twist t V) (fun y => χ y)) ^ 8 ≤
      (d.divisors.card:ℝ) / √Z + loss K Z p + 8*d*((K+7* |t| *A)/p) := by
  refine (log_or_primitive hd hχ hv ht Z hz h).trans (add_le_add le_rfl ?_)
  rw [jump_drift]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (twist_jump hv t) (Nat.cast_nonneg _)) (by positivity)

end Mellin

end
end
end Complements
