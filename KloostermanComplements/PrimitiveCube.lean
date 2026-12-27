module

public import KloostermanComplements.ZeroProducts
public import PrimeVariance.Gauss
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform elementary cubic norm bound for all primitive characters -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Spectrum Shifts Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q] {V W : ZMod q → ℂ} {ν : ℝ}

open DirichletCharacter

variable {χ : DirichletCharacter ℂ q}

theorem ft_dirichlet (hχ : χ.IsPrimitive) (ξ : ZMod q) :
    ft (fun x => χ x) ξ = χ⁻¹ (-ξ) * gaussSum χ ZMod.stdAddChar / q := by
  rw [ft,Fintype.expect_eq_sum_div_card,ZMod.card,
    ← gaussSum_mulShift_of_isPrimitive _ hχ,gaussSum]
  refine congrArg (fun z : ℂ => z/q) (sum_congr rfl fun x _ => ?_)
  rw [← wave_neg,wave,AddChar.mulShift_apply,mul_comm x]

theorem ft_dirichlet_norm (hχ : χ.IsPrimitive) (ξ : ZMod q) :
    ‖ft (fun x => χ x) ξ‖ ≤ 1 / √q := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [ft_dirichlet hχ,norm_div,norm_mul,Complex.norm_natCast,norm_gaussSum_stdAddChar hχ,
    div_le_div_iff₀ hp (Real.sqrt_pos.mpr hp),mul_assoc,Real.mul_self_sqrt hp.le,one_mul]
  exact mul_le_of_le_one_left hp.le (DirichletCharacter.norm_le_one χ⁻¹ _)

theorem primitive_cube (hχ : χ.IsPrimitive) :
    gowersNorm 3 (fun x => χ x) ^ 8 ≤ incidence q / √q := by
  refine (fourier_cube (V := fun x => χ x) (fun x => χ.norm_le_one _)
    (fun x y => map_mul χ x y) (ft_dirichlet_norm hχ)).trans_eq ?_
  ring

theorem primitive_divisors (hχ : χ.IsPrimitive) :
    gowersNorm 3 (fun x => χ x) ^ 8 ≤ q.divisors.card / √(q:ℝ) :=
  (primitive_cube hχ).trans (div_le_div_of_nonneg_right (incidence_le q) (by positivity))

theorem primitive_sixteenth (hχ : χ.IsPrimitive) :
    gowersNorm 3 (fun x => χ x) ^ 16 * q ≤ (q.divisors.card:ℝ)^2 := by
  have he := (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q)))).mp
    (primitive_divisors hχ)
  have ht := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (gowersNorm_nonneg 2 _) 8) (by positivity)) he 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul] at ht
  exact ht

end LocalCube

end
end
end Complements
