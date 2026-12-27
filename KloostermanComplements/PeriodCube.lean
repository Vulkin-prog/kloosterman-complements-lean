module

public import KloostermanComplements.PeriodicDrift
public import KloostermanComplements.PrimitiveCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding a modulated character by either of two single cubic norms -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Shifts

variable {q d : ℕ} [NeZero q] [NeZero d] {V : ZMod q → ℂ}
  {W : ZMod d → ℂ} {ε : ℝ}

omit [NeZero q] [NeZero d] in
theorem mixed_unit (hd : d ∣ q) (hv : UnitBound V) (hw : UnitBound W) :
    UnitBound (mixedWeight hd V W) := by
  intro x
  rw [mixedWeight,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv x)).trans (hw _)

theorem mean_unit_four (hv : UnitBound V) (h k : ZMod q) :
    ‖squareMean V h k‖ ≤ 1 := mean_unit (four_unit hv h k)

theorem square_perturbation {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : ‖x-y‖ ≤ ε) : ‖x‖^2 ≤ ‖y‖^2 + 2*ε := by
  have hn := (norm_nonneg _).trans he
  have hl := (norm_sub_norm_le x y).trans he
  nlinarith [mul_le_mul hl (show ‖x‖+‖y‖ ≤ 2 by linarith) (by positivity) hn]

theorem period_pair (hd : d ∣ q) (hv : UnitBound V) (hw : UnitBound W) (h k : ZMod q) :
    ‖squareMean (mixedWeight hd V W) h k‖^2 ≤
      ‖squareMean V h k‖^2 * ‖squareMean W (reduce hd h) (reduce hd k)‖^2 +
      8*d*drift V 1 := by
  have he : ‖squareMean V h k * squareMean W (reduce hd h) (reduce hd k)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mean_unit_four hv _ _)).trans
      (mean_unit_four hw _ _)
  have ht := square_perturbation (mean_unit_four (mixed_unit hd hv hw) h k) he
    (split_square hd hv hw h k)
  rw [norm_mul,mul_pow] at ht
  linarith

theorem period_cube (hd : d ∣ q) (hv : UnitBound V) (hw : UnitBound W) :
    gowersNorm 3 (mixedWeight hd V W) ^ 8 ≤
      min (gowersNorm 3 V ^ 8) (gowersNorm 3 W ^ 8) + 8*d*drift V 1 := by
  have he := expect_le_expect (s := univ) fun h _ =>
    expect_le_expect (s := univ) fun k _ => period_pair hd hv hw h k
  simp only [expect_add_distrib,Fintype.expect_const] at he
  rw [cube_order_three,cube_order_three V,cube_order_three W]
  refine he.trans (add_le_add (le_min ?_ ?_) le_rfl)
  · refine expect_le_expect fun h _ => expect_le_expect fun k _ => ?_
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mean_unit_four hw _ _))
  rw [← Sampling.expect_quotient (reduce hd) (reduce_surj hd)
    (fun h => 𝔼 k, ‖squareMean W h k‖^2)]
  refine expect_le_expect fun h _ => ?_
  rw [← Sampling.expect_quotient (reduce hd) (reduce_surj hd)
    (fun k => ‖squareMean W (reduce hd h) k‖^2)]
  exact expect_le_expect fun k _ => mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (mean_unit_four hv _ _))

theorem primitive_weighted (hd : d ∣ q) (hv : UnitBound V)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) :
    gowersNorm 3 (mixedWeight hd V (fun y => χ y)) ^ 8 ≤
      min (gowersNorm 3 V ^ 8) (d.divisors.card / √(d:ℝ)) + 8*d*drift V 1 := by
  refine (period_cube hd hv (W := fun y => χ y) ?_).trans
    (add_le_add (min_le_min le_rfl (primitive_divisors hχ)) le_rfl)
  exact fun _ => χ.norm_le_one _

end LocalCube

end
end
end Complements
