module

public import KloostermanComplements.AlignedShift
public import KloostermanComplements.ProductMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower bound for each sheared two-step box without an additive error -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}

def rowShare (M N S b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) :=
  𝔼 m ∈ dyad M, portion (derivative g θ m) (S/N) b m

omit [NeZero h] in
theorem share_nn : 0 ≤ rowShare M N S b g θ :=
  expect_nonneg fun _ _ => portion_nn ..

omit [NeZero h] [NeZero p] in
theorem twin_shift (g : ZMod p → ℂ) (θ : ZMod p) (i : ℤ)
    (z : ZMod h) (x : ZMod p) :
    twin g (θ+i) i (z,x) =
      derivative g θ (height z) (x+(i:ZMod p)*(height z:ZMod p)) := by
  simp only [twin,line,derivative,deltaPlus]
  rw [add_mul,add_comm (θ*_ : ZMod p),add_assoc]

theorem sum_cylinder (hp : 0 < M) (hh : 4*M < h) (i : ℤ) (b : ℝ)
    (g : ZMod p → ℂ) (θ : ZMod p) :
    (∑ m ∈ dyad M, 𝔼 x, windowed N S b g θ m x *
      star (derivative g θ m (x+(i:ZMod p)*m))) =
        (h:ℂ)*(𝔼 z, screen h M N S b g θ z*star (twin g (θ+i) i z)) := by
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [pairs,Fintype.expect_eq_sum_div_card,ZMod.card,mul_div_cancel₀ _ hh',
    ← sum_height hp hh (Subset.refl (dyad M))]
  refine sum_congr rfl fun z _ => ?_
  simp only [twin_shift,screen,sheet]
  by_cases hz : height z ∈ dyad M <;> simp [hz]

theorem cylinder_gain (ht : Strip h T M) (hm : 2 ≤ M)
    (hw : Width p (S/N)) (hi : |(i:ℝ)|*(2*(S/N)) ≤ 1/16)
    (b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) :
    rowShare M N S b g θ ≤
      264*‖𝔼 z, screen h M N S b g θ z*star (twin g (θ+i) i z)‖ := by
  let A := 𝔼 z, screen h M N S b g θ z*star (twin g (θ+i) i z)
  have he (m : ℤ) : portion (derivative g θ m) (S/N) b m ≤
      12*(additive (i*b) * (𝔼 x, windowed N S b g θ m x *
        star (derivative g θ m (x+(i:ZMod p)*m)))).re := by
    refine (portion_bound hw _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (aligned_row hw hi (derivative g θ m) b m)
      (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by unfold windowed tubeRow;dsimp;ring)
  have hh := sum_le_sum (s := dyad M) fun m _ => he m
  rw [← mul_sum,← Complex.re_sum,← mul_sum,sum_cylinder ht.mp ht.lower] at hh
  have hu : (additive (i*b)*((h:ℂ)*A)).re ≤ (h:ℝ)*‖A‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul,Plane.additive_norm,one_mul,norm_mul,Complex.norm_natCast]
  rw [rowShare,expect_eq_sum_div_card,div_le_iff₀ (by exact_mod_cast
    card_pos.mpr (dyad_live hm) : (0:ℝ) < (dyad M).card)]
  refine hh.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 12)).trans ?_)
  have h₁ : (h:ℝ) ≤ 22*(dyad M).card := by linarith [ht.upper,dyad_lower hm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by unfold A;ring)

theorem shared_gain [NeZero T] [NeZero R] (ht : Strip h T M) (hm : 2 ≤ M)
    (hw : Width p (S/N)) (hR : R*(2*(S/N)) ≤ 1/16) (hr : 0 ≤ S/N)
    (b : ℝ) (hg : UnitBound g) (θ : ZMod p) :
    (rowShare M N S b g θ / 264)^4 ≤ bTwo T R θ 0 (screen h M N S b g θ) := by
  refine le_expect (univ_nonempty (α := Fin R)) fun j _ => ?_
  have hi := (mul_le_mul_of_nonneg_right (index_abs j)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)).trans hR
  have he := cylinder_gain ht hm hw hi b g θ
  rw [mul_comm] at he
  refine (pow_le_pow_left₀ (div_nonneg share_nn (by norm_num))
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 264)).mpr he) 4).trans ?_
  have hf := twin_bound ht.tUpper ht.lower
    (sheet_confined h (Subset.refl (dyad M)) (windowed N S b g θ)) hg
    (θ+(index j:ZMod p)) (index j)
  simpa only [Shifts.slope,screen,track,baseLine,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    zero_add] using hf

end Products

end
end
end Complements
