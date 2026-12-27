module

public import KloostermanComplements.CubeRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Retaining the full density of the origin when estimating mixed cubes -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {j : ℕ}
  {φ : H →+ G} {F : (Fin j → Bool) → G → ℂ}

variable [Fintype G] [Fintype H] {B : ℝ}

theorem conjugate_norm (k : ℕ) (z : ℂ) : ‖conjugationPower k z‖ = ‖z‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ‖star (conjugationPower k z)‖ = _
    rw [norm_star,ih]

theorem moment_bound (hf : ∀ ω x, ‖F ω x‖ ≤ B) :
    ‖mixedGowersMoment j F‖ ≤ B^(2^j) := by
  rw [mixedGowersMoment_eq_expect_cube]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun h _ => ?_).trans_eq (Fintype.expect_const _))
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _))
  rw [mixedCubeProduct,norm_prod]
  refine (prod_le_prod₀ (g := fun _ => B) (fun _ _ => norm_nonneg _) ?_).trans_eq ?_
  · intro ω _
    rw [conjugate_norm]
    exact hf _ _
  simp [prod_const,Fintype.card_fun]

theorem norm_bound (j : ℕ) (V : G → ℂ) (hB : 0 ≤ B) (hv : ∀ x, ‖V x‖ ≤ B) :
    gowersNorm (j+1) V ≤ B := by
  apply le_of_pow_le_pow_left₀ (by positivity : 2^(j+1) ≠ (0:ℕ)) hB
  rw [gowersNorm_pow,← norm_gowersMoment,← mixedGowersMoment_const]
  exact moment_bound (fun _ => hv)

theorem one_corner {F : (Fin (j+1) → Bool) → G → ℂ}
    (hB : 0 ≤ B) (hf : ∀ ω, ω ≠ corner (j+1) → ∀ x, ‖F ω x‖ ≤ B) :
    ‖mixedGowersMoment (j+1) F‖ ≤ gowersNorm (j+1) (F (corner (j+1))) *
      B^(2^(j+1)-1) := by
  refine (norm_mixedGowersMoment_le j F).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ (corner (j+1)))]
  refine mul_le_mul_of_nonneg_left ?_ (gowersNorm_nonneg _ _)
  refine (prod_le_prod₀ (g := fun _ => B) (fun _ _ => gowersNorm_nonneg _ _) ?_).trans_eq ?_
  · exact fun ω hω => norm_bound j _ hB (hf ω (mem_erase.mp hω).1)
  rw [prod_const,card_erase_of_mem (mem_univ _)]
  simp [Fintype.card_fun]

theorem subgroup_bound {F : (Fin (j+1) → Bool) → G → ℂ}
    (hi : Function.Injective φ)
    (hs : ∀ x, x ∉ Set.range φ → F (corner (j+1)) x = 0)
    (hB : 0 ≤ B) (hf : ∀ ω, ω ≠ corner (j+1) → ∀ x, ‖F ω x‖ ≤ B) :
    ‖mixedGowersMoment (j+1) F‖ ≤ ((Fintype.card H:ℝ)/Fintype.card G) *
      (gowersNorm (j+1) (fun x => F (corner (j+1)) (φ x)) * B^(2^(j+1)-1)) := by
  rw [subgroup_identity hi hs,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun h _ => ?_).trans_eq (Fintype.expect_const _))
  have he := one_corner (F := sliced φ F h) hB (fun ω hω _ => hf ω hω _)
  rwa [slice_corner] at he

end LocalCube

end
end
end Complements
