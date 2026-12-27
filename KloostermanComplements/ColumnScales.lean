module

public import KloostermanComplements.NonzeroMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial scales for the discrete sampling estimate -/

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

/-- U is Y to the power c/32. The inequalities here will also be useful
when invoking the lemma with slack in the Gowers norm. -/
structure Scales (Y H U : ℝ) : Prop where
  lower : 2 ≤ H
  one : 1 ≤ U
  cap : H ≤ U^2
  room : U^512 ≤ Y^(rho 4)
  large : U^1024 ≤ Y

theorem scales_of_power (hc : 0 < c) (hc' : c ≤ rho 4/16) (hy : 1 ≤ Y)
    (hh : 2 ≤ H) (hu : H ≤ Y^(c/16)) : Scales Y H (Y^(c/32)) := by
  refine ⟨hh,Real.one_le_rpow hy (by linarith),?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
    exact hu.trans (Real.rpow_le_rpow_of_exponent_le hy (by norm_num;linarith))
  · rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num;linarith)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
  exact (Real.rpow_le_rpow_of_exponent_le hy
    (by norm_num [rho] at *;linarith : c/32*(1024:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)

namespace Scales
variable (a : Scales Y H U)
include a

theorem upos : 0 < U := zero_lt_one.trans_le a.one
theorem hpos : 0 < H := by linarith [a.lower]
theorem hone : 1 ≤ H := by linarith [a.lower]
theorem floor_U : 2 ≤ U^2 := a.lower.trans a.cap

theorem le_y {m : ℕ} (hm : m ≤ 1024) : U^m ≤ Y :=
  (pow_le_pow_right₀ a.one hm).trans a.large

theorem le_hy {m : ℕ} (hm : 2*m ≤ 1024) : H^m ≤ Y := by
  refine (pow_le_pow_left₀ a.hpos.le a.cap m).trans ?_
  rw [← pow_mul]
  exact a.le_y hm

theorem hle : H ≤ Y := by simpa using a.le_hy (m := 1) (by decide)
theorem two : 2 ≤ Y := a.lower.trans a.hle
theorem base : 1 ≤ Y := a.hone.trans a.hle
theorem ypos : 0 < Y := a.hpos.trans_le a.hle

theorem small_power {m n : ℕ} (hmn : 2*m*n ≤ 1024) (hn : 0 < n) :
    H^m ≤ Y^(1/(n:ℝ)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ hn.ne' (Real.rpow_nonneg a.ypos.le _)
  rw [← pow_mul,← Real.rpow_mul_natCast a.ypos.le,one_div,inv_mul_cancel₀ hn'.ne',
    Real.rpow_one]
  exact a.le_hy (by rw [← mul_assoc];exact hmn)

theorem column_room : 2*H*H ≤ Y^(rho 4/16) := by
  have h := a.hpos
  have hu := a.upos
  have hy := a.ypos
  have he : 2*H*H ≤ U^32 := calc
    _ ≤ U^2 * U^2 * U^2 := by gcongr; exact a.floor_U; exact a.cap; exact a.cap
    _ = U^6 := by ring
    _ ≤ U^32 := pow_le_pow_right₀ a.one (by decide)
  refine he.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,← Real.rpow_mul_natCast hy.le,show rho 4/16*((16:ℕ):ℝ)=rho 4 by norm_num]
  exact a.room

theorem sample_min : 0 < ⌈U^192⌉₊ := Nat.ceil_pos.mpr (by have := a.upos;positivity)
theorem sample_max : (⌈U^192⌉₊:ℝ) ≤ 2*U^192 := by
  have hp := one_le_pow₀ (n := 192) a.one
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)

theorem observation : H^3 ≤ Y^(1/12:ℝ) := a.small_power (n := 12) (by decide) (by decide)

theorem frequency (hd : |(D:ℝ)| ≤ H) : (⌈U^192⌉₊:ℝ)*|(D:ℝ)| ≤ Y^(2-5*rho 4/2) := by
  have hp := a.upos
  calc
    _ ≤ (2*U^192)*H := mul_le_mul a.sample_max hd (abs_nonneg _) (by positivity)
    _ ≤ (U^2*U^192)*(U^2) := by
      have := a.hpos
      gcongr
      · exact a.floor_U
      · exact a.cap
    _ = U^196 := by ring
    _ ≤ Y := a.le_y (by decide)
    _ ≤ _ := Real.self_le_rpow_of_one_le a.base (by norm_num [rho])

end Scales

end Columns

end Plane

end
end
end Complements
