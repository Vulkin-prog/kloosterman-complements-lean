module

public import KloostermanComplements.TetrahedronScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A free choice of the face detection scale -/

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

namespace Scales
variable (hs : Scales h p R T M N S C D)
include hs
omit [NeZero h] [NeZero p] [NeZero R] [NeZero T]

theorem threshold (hz : D^12/2048 ≤ Z) : Threshold 4 Z := by
  have ha := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    hs.big 12) (show (0:ℝ) ≤ 2048 by norm_num)).trans hz
  exact ⟨by norm_num,le_trans (by norm_num) ha,le_trans (by norm_num) ha,
    le_trans (by norm_num) ha,le_trans (by norm_num) ha⟩

theorem tests (hz : D^12/2048 ≤ Z) (hz' : Z ≤ D^32)
    (hq : 2048*D*Z^37 ≤ Q) (q : ℤ) (hi : q ∈ denominators D) :
    Detection h M N S Z Q (radius M S D) q := by
  obtain ⟨hp,hu⟩ := mem_den.mp hi
  have ha := hs.threshold hz
  have hm := hs.mp
  have hd := zero_lt_one.trans_le hs.one
  have ht := zero_lt_one.trans_le hs.scale
  have he := zero_lt_one.trans_le ha.one
  refine ⟨ha,?_,hs.rows,hs.mn,hs.scale,hp,?_,?_,by unfold radius;positivity⟩
  · have hl := hs.length
    rw [show (1568:ℕ) = 32*49 by decide,pow_mul] at hl
    exact (pow_le_pow_left₀ he.le hz' 49).trans hl
  · exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans hq
  exact (hs.test_error hu hp).trans (div_le_div_of_nonneg_right hz hm.le)

theorem tested (hz : D^12/2048 ≤ Z) (hz' : Z ≤ D^32)
    (hq : 2048*D*Z^37 ≤ Q) :
    Tested h p R T M N S C D Z Q (radius M S D) (radius M S (D^2)) (radius M S (D^4)) := by
  have h₁ := le_self_pow₀ hs.one (by decide : 2 ≠ 0)
  have h₂ := pow_le_pow_right₀ hs.one (by decide : 2 ≤ 4)
  have h₃ := h₁.trans h₂
  exact ⟨hs.toResolution,hs.tLower,hs.tUpper,hs.ready le_rfl h₃,hs.ready h₁ h₂,
    hs.ready h₃ le_rfl,hs.short le_rfl h₃,hs.short h₁ h₂,hs.short h₃ le_rfl,hs.tests hz hz' hq⟩

end Scales

def tetraCost (C : ℝ) := 46*chargeCost C + 151007233

theorem optimized (hs : Scales h p R T M N S C D)
    (hz : D^12 ≤ Z) (hz' : Z ≤ D^32) (hq : D*Z^37 ≤ Q)
    (hl : Localized M N S V) (hu : UnitBound V) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := R) h T θ) V ≤
      tetraCost C * (1/D + D^14 * S^3 * √(1/Z+arcEnergy M N S Q V)) := by
  have hd := zero_lt_one.trans_le hs.one
  have ht := zero_lt_one.trans_le hs.scale
  have hp := chargeCost_pos hs.constant
  have he : 0 < Z := lt_of_lt_of_le (by positivity) hz
  have hQ : 2048*D*(Z/2048)^37 ≤ Q := by
    refine le_trans ?_ hq
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by norm_num)]
    exact le_trans (le_of_eq (by ring : _ = D*Z^37*2048))
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have hb := hs.tested (div_le_div_of_nonneg_right hz (by norm_num))
    ((div_le_self he.le (by norm_num : (1:ℝ) ≤ 2048)).trans hz') hQ
  have hi := arc_nn (M := M) (N := N) (S := S) (Q := Q) (V := V)
  have hr : √(1/(Z/2048)+arcEnergy M N S Q V) ≤ 46*√(1/Z+arcEnergy M N S Q V) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    rw [div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    linarith [inv_pos.mpr he]
  refine (hb.bound hl hu θ).trans ?_
  have hi' := mul_le_mul_of_nonneg_left hr (show 0 ≤ chargeCost C * D^14*S^3 by positivity)
  have hh : 0 ≤ chargeCost C / D := by positivity
  have hu' : 0 ≤ D^14*S^3*√(1/Z+arcEnergy M N S Q V) := by positivity
  unfold tetraCost
  simp only [div_eq_mul_inv] at hi' hh hu' ⊢
  linarith

theorem tetraCost_pos (hc : 1 ≤ C) : 0 < tetraCost C :=
  add_pos (mul_pos (by norm_num) (chargeCost_pos hc)) (by norm_num)

theorem power_version (hs : Scales h p R T M N S C D)
    {j : ℕ} (hj : 12 ≤ j) (hj' : j ≤ 32)
    (hl : Localized M N S V) (hu : UnitBound V) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := R) h T θ) V ≤
      tetraCost C * (1/D + D^14 * S^3 * √(1/D^j+arcEnergy M N S (D^(1+37*j)) V)) :=
  optimized hs (pow_le_pow_right₀ hs.one hj) (pow_le_pow_right₀ hs.one hj')
    (le_of_eq (by rw [pow_add,pow_one,Nat.mul_comm 37 j,pow_mul])) hl hu θ

theorem proposition_7_1 (hs : Scales h p R T M N S C D)
    (hl : Localized M N S V) (hu : UnitBound V) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := R) h T θ) V ≤
      tetraCost C * (1/D + D^14 * S^4 * √(1/D^32+arcEnergy M N S (D^1185) V)) := by
  have hc := tetraCost_pos hs.constant
  have hd := zero_lt_one.trans_le hs.one
  have ha := zero_lt_one.trans_le hs.scale
  have hi := pow_le_pow_right₀ hs.scale (by decide : 3 ≤ 4)
  have he := power_version hs (j := 32) (by decide) le_rfl hl hu θ
  rw [show (1+37*32:ℕ) = 1185 by decide] at he
  refine he.trans ?_
  gcongr

end Spectrum

end
end
end Complements
