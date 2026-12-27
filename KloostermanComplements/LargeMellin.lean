module

public import KloostermanComplements.MellinMixtures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large-parameter bound by expanding only the vertex at the origin -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

omit [NeZero l] in
theorem insert_family (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (hw : Family R A K Q T (large Z) W) (hl : l ∈ Icc 1 R)
    (hf : Front F) (hb : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖insertAt 3 (W l) F‖ ≤ Q * ((1/l) * (3*Q*Z^(-(1/16):ℝ)*B^7)) := by
  have hp := zero_lt_one.trans_le hz
  have hq := zero_lt_one.trans_le b.norm
  have : NeZero l := ⟨(show 0 < l from (mem_Icc.mp hl).1).ne'⟩
  rw [expose_origin]
  refine hw _ hl (remainder F) _ (by positivity) ?_
  rintro f ⟨d,hd,χ,t,V,hr,hχ,hv,hs,ht,hh,rfl⟩
  have he := one_high b hz hZ hv hs hχ hr ht hh hf hb hF
  rw [expose_origin] at he
  exact he

theorem insert_large (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (hw : Family R A K Q T (large Z) W)
    (hf : Front F) (hb : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖insertAt 3 (total R W) F‖ ≤ 3*Q^3*Z^(-(1/16):ℝ)*B^7 := by
  have hp := zero_lt_one.trans_le hz
  have hq := zero_lt_one.trans_le b.norm
  have hr : R ≤ p := by have := b.size;omega
  have hR : (0:ℝ) < R := by exact_mod_cast (show 0 < R from b.range)
  have he : harmonicMass R ≤ Q :=
    (harmonic_upper R).trans ((add_le_add le_rfl
      (Real.log_le_log hR (Nat.cast_le.mpr hr))).trans b.logs)
  have hi : insertAt 3 (total R W) F = ∑ l ∈ Icc 1 R, insertAt 3 (W l) F := by
    simp only [expose_origin,total,sum_mul,expect_sum_comm]
  rw [hi]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi' =>
    insert_family b hz hZ hw hi' hf hb hF).trans ?_)
  simp only [one_div,← mul_sum,← sum_mul]
  change Q*(harmonicMass R * _) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 3*Q*Z^(-(16:ℝ)⁻¹)*B^7)) hq.le).trans_eq ?_
  ring

theorem large_mellin (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (hw : Family R A K Q T (large Z) W) :
    gowersNorm 3 (total R W) ≤ 2*Q^3*Z^(-(1/128):ℝ) := by
  have hp := zero_lt_one.trans_le hz
  have hq := zero_lt_one.trans_le b.norm
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [← norm_cube]
  refine (insert_large b hz hZ hw hw.front (sq_nonneg Q) (hw.bound b)).trans ?_
  rw [mul_pow (2*Q^3),← Real.rpow_mul_natCast hp.le,
    show (-(1/128):ℝ)*↑(8:ℕ) = -(1/16) by norm_num]
  calc
    _ = 3*Q^17*Z^(-(1/16):ℝ) := by ring
    _ ≤ 256*Q^24*Z^(-(1/16):ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) (pow_le_pow_right₀ b.norm (by decide))
        (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem large_paper (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (hw : Family R A K Q T (large Z) W) :
    gowersNorm 3 (total R W) ≤ 2*Q^3*Z^(-(1/75264):ℝ) :=
  (large_mellin b hz hZ hw).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hz (by norm_num))
    (by have := b.norm;positivity))

end Mellin

end
end
end Complements
