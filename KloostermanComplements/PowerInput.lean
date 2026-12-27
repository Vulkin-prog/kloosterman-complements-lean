module

public import KloostermanComplements.FiniteRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Putting the finite estimates on a uniform power scale -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Filter

variable {δ Y : ℝ} {a : ℤ}

theorem eventual_scale (hd : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, FreeNumerator.Scale Y (Y^δ) := by
  have he : 0 < δ/2 := by linarith
  obtain ⟨C,_,hC⟩ := FreeNumerator.Scale.exists_mul he
  filter_upwards [eventually_ge_atTop (2:ℝ),(tendsto_rpow_atTop he).eventually
    (eventually_ge_atTop C)] with Y hy hc
  have hp : 0 < Y := by linarith
  refine (hC Y hy).increase ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add hp,show δ/2+δ/2=δ by ring]

theorem eventual_columns (hd : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ w : Setting, w.Y = Y → w.x = Y^δ → ColumnEstimate w := by
  obtain ⟨C,_,hC⟩ := finite_uniform 32 hd
  filter_upwards [(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C)]
    with Y hc w hY hx
  subst Y
  rw [← hx] at hc
  intro d P _ _ D s Q g h hj
  refine (hC h hj).trans ?_
  rw [← hx,sq]
  have hp := w.xp
  have hy := w.yp
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le)
    (by unfold rate Setting.scaleU;positivity)

theorem scales_delta (w : Setting) (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16)
    (hx : w.x = w.Y^δ) : Scales w.Y w.height w.scaleU := by
  have hp := w.yp
  have he : w.height = w.Y^(492800*δ/16) := by
    rw [w.hpower,hx,← Real.rpow_mul_natCast hp.le]
    congr 1;norm_num;ring
  have hh : w.scaleU = w.Y^(492800*δ/32) := by
    rw [Setting.scaleU,hx,← Real.rpow_mul_natCast hp.le]
    congr 1;norm_num;ring
  rw [hh]
  exact scales_of_power (by positivity) hu w.yone w.htwo he.le

theorem room_delta (hy : 1 ≤ Y) (hu : 492800*δ ≤ rho 4/16) :
    (Y^δ)^1000000 ≤ Y := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hy)]
  have he : δ*((1000000:ℕ):ℝ) ≤ 1 := by
    norm_num [rho] at hu ⊢
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hy he).trans_eq (Real.rpow_one Y)

theorem field_delta (w : Setting) {P : ℕ} [Fact P.Prime] {f : ZMod P → ℂ}
    (hx : w.x = w.Y^δ) (hu : gowersNorm 3 f ≤ w.Y^(-(492800*δ))) :
    gowersNorm 3 f ≤ 1/w.scaleU^32 := by
  have hp := w.yp
  rw [Setting.scaleU,hx,← pow_mul,← Real.rpow_mul_natCast hp.le,
    show δ*((15400*32:ℕ):ℝ) = 492800*δ by norm_num;ring]
  rwa [Real.rpow_neg hp.le,← one_div] at hu

end Amplification

end
end
end Complements
