module

public import KloostermanComplements.FiniteColumn
public import FreeNumerator.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing all logarithms and the number of admissible contents uniformly -/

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

open FreeNumerator (Scale)

theorem fee_bound {m : ℕ} [NeZero m] (hs : Scale Y V) (hm : (m:ℝ) ≤ Y^15) :
    Sampling.Arc.fee m ≤ 40 * V := by
  have ht := Real.log_le_log (by exact_mod_cast NeZero.pos m : (0:ℝ)<m) hm
  rw [Real.log_pow] at ht
  norm_num at ht
  unfold Sampling.Arc.fee
  linarith [hs.one,hs.log]

theorem limit_bound (hs : Scale Y V) : overhead (limit Y) ≤ 40*V := by
  have hh := one_le_pow₀ (n := 12) hs.xone
  have hy := hs.xpos
  apply fee_bound hs
  unfold limit
  push_cast
  calc
    _ ≤ 5*Y^12 := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Y^12)]
    _ ≤ Y^3*Y^12 :=
      mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 2^3).trans
        (pow_le_pow_left₀ (by norm_num) hs.base _)) (by positivity)
    _ = _ := by ring

/-- A single implicit constant suffices simultaneously for all H, all
allowed prime fields, all coefficients, all supports and all contents. -/
theorem finite_uniform (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y H U : ℝ} {d p : ℕ} [NeZero d] [Fact p.Prime] {D : ℤ}
      {F : Finset Face} {Q : Quad p} {g : Residue d → Residue d → ℂ},
      Input Y H U F Q D g → F.card ≤ J →
      ‖columnSum (H*Y) F Q D g‖ ≤ C * Y^ε * rate Y U := by
  obtain ⟨C,hC,hc⟩ := exists_uniform
  let δ := ε/((J+15:ℕ):ℝ)
  obtain ⟨A,hA,hX⟩ := Scale.exists_mul (by unfold δ;positivity : 0 < δ)
  have hc' := coefficient_pos hC J
  have ha := zero_lt_one.trans_le hA
  refine ⟨coefficient C J * (40*A)^(J+15),by positivity,?_⟩
  intro Y H U d p _ _ D F Q g a hj
  have hh := hX Y a.scales.two
  have hy := a.scales.ypos
  have hv : 1 ≤ 40*(A*Y^δ) := by linarith [hh.one]
  have hp : (p:ℝ) ≤ Y^15 := calc
    _ ≤ H*Y := a.prime_upper
    _ ≤ Y*Y := mul_le_mul_of_nonneg_right a.scales.hle hy.le
    _ ≤ Y^15 := by rw [← sq];exact pow_le_pow_right₀ a.scales.base (by decide)
  have hl := hh.divisors (a.divisor_le.trans a.scales.hle)
  refine (a.finite hC hc hv (fee_bound hh hp) (limit_bound hh)
    (hl.trans (by linarith [hh.one])) hj).trans_eq ?_
  rw [← mul_assoc (40:ℝ) A,mul_pow,← Real.rpow_mul_natCast hy.le,
    show δ*((J+15:ℕ):ℝ) = ε by unfold δ;field_simp]
  ring

theorem rate_eq (hy : 0 < Y) (c : ℝ) :
    rate Y (Y^(c/32)) = Y^(2-7*c/32) := by
  rw [rate,← Real.rpow_mul_natCast hy.le,Real.rpow_sub hy,Real.rpow_two,
    show c/32*((7:ℕ):ℝ) = 7*c/32 by norm_num;ring]

theorem weight_eq (hy : 0 < Y) (c : ℝ) :
    Y^(-c) = 1/(Y^(c/32))^32 := by
  rw [← Real.rpow_mul_natCast hy.le,show c/32*((32:ℕ):ℝ) = c by norm_num,
    Real.rpow_neg hy.le,one_div]

end Columns

end Plane

end
end
end Complements
