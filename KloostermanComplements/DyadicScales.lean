module

public import KloostermanComplements.TetrahedronBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The height and step lengths of Sections 6 to 8 -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}
variable {R T : ℕ} [NeZero R] [NeZero T] {d : Den}

structure Aspect (p : ℕ) (M N S C D : ℝ) : Prop
    extends Resolution p M N S C where
  lower : M*N ≤ C*p
  mn : M ≤ N
  big : 10^10 ≤ D
  sd : S ≤ D
  cd : C ≤ D
  length : D^1568 ≤ M

section
omit [NeZero h] [NeZero p] [NeZero R] [NeZero T]
theorem periods_exist (hm : 800 ≤ M) :
    10*M ≤ (⌈10*M⌉₊:ℝ) ∧ (⌈10*M⌉₊:ℝ) ≤ 11*M ∧
    M ≤ 800*⌊M/400⌋₊ ∧ (⌊M/400⌋₊:ℝ) ≤ M/400 := by
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (show 0 ≤ 10*M by linarith)],
    by linarith [Nat.lt_floor_add_one (M/400)],Nat.floor_le (by linarith)⟩

namespace Aspect

variable (ha : Aspect p M N S C D)
include ha

theorem one : 1 ≤ D := le_trans (by norm_num) ha.big

theorem room : 10^10*S^3 ≤ M := by
  refine le_trans (mul_le_mul ha.big (pow_le_pow_left₀ (zero_le_one.trans ha.scale) ha.sd 3)
    (by have := ha.scale;positivity) (zero_le_one.trans ha.one)) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ ha.one (by decide : 4 ≤ 1568)).trans ha.length

theorem large : 800 ≤ M := by
  linarith [ha.room,one_le_pow₀ (n := 3) ha.scale]

theorem shifts : M ≤ 2*S^3*⌊M/S^3⌋₊ := by
  have ht := zero_lt_one.trans_le ha.scale
  have hi := (div_lt_iff₀ (show 0 < S^3 by positivity)).mp (Nat.lt_floor_add_one (M/S^3))
  linarith [ha.room,show 0 ≤ S^3 by positivity]

theorem scales : Scales ⌈10*M⌉₊ p ⌊M/S^3⌋₊ ⌊M/400⌋₊ M N S C D := by
  obtain ⟨hl,_,ht,hu⟩ := periods_exist ha.large
  have hle : ⌊M/400⌋₊ ≤ ⌈10*M⌉₊ := by
    exact_mod_cast (show (⌊M/400⌋₊:ℝ) ≤ ⌈10*M⌉₊ by linarith [ha.large])
  exact ⟨ha.toResolution,ha.lower,ha.mn,by linarith [ha.large],ht,hle,ha.shifts,
    ha.big,ha.sd,ha.cd,ha.length⟩

theorem nonzero : NeZero ⌈10*M⌉₊ ∧ NeZero ⌊M/400⌋₊ ∧ NeZero ⌊M/S^3⌋₊ := by
  have ht := zero_lt_one.trans_le ha.scale
  have hr : (0:ℝ) < ⌊M/S^3⌋₊ := pos_of_mul_pos_right (ha.mp.trans_le ha.shifts) (by positivity)
  have hc : (0:ℝ) < ⌊M/400⌋₊ := by linarith [ha.mp,ha.scales.tLower]
  have hh : (0:ℝ) < ⌈10*M⌉₊ := by linarith [ha.mp,ha.scales.rows]
  exact ⟨⟨Nat.ne_of_gt (by exact_mod_cast hh)⟩,⟨Nat.ne_of_gt (by exact_mod_cast hc)⟩,
    ⟨Nat.ne_of_gt (by exact_mod_cast hr)⟩⟩
end Aspect

end

theorem at_paper_scales (ha : Aspect p M N S C (S^520))
    [NeZero ⌈10*M⌉₊] {U : Cylinder ⌈10*M⌉₊ p → ℂ}
    (hl : Localized M N S U) (hu : UnitBound U) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := ⌊M/S^3⌋₊) ⌈10*M⌉₊ ⌊M/400⌋₊ θ) U ≤
      tetraCost C * (1/S^520 + (S^520)^14 * S^3 * √(1/(S^520)^32+
        arcEnergy M N S ((S^520)^1185) U)) := by
  obtain ⟨_,ht,hr⟩ := ha.nonzero
  exact power_version ha.scales (by decide : 12 ≤ 32) le_rfl hl hu θ

end Spectrum

end
end
end Complements
