module

public import BilinearSampling.CubeTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A subgroup identity for a mixed cube with one supported vertex -/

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

def corner (j : ℕ) : Fin j → Bool := fun _ => false

def sliced (φ : H →+ G) (F : (Fin j → Bool) → G → ℂ) (h : Fin j → G)
    (ω : Fin j → Bool) (x : H) :=
  F ω (φ x + cubeShift h ω)

theorem slice_corner (φ : H →+ G) (F : (Fin j → Bool) → G → ℂ)
    (h : Fin j → G) : sliced φ F h (corner j) = fun x => F (corner j) (φ x) := by
  funext x
  have he : cubeShift h (corner j) = 0 := by simp [cubeShift,corner]
  simp [sliced,he]

theorem cube_add (h k : Fin j → G) (ω : Fin j → Bool) :
    cubeShift (h+k) ω = cubeShift h ω + cubeShift k ω := by
  simp only [cubeShift,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases ω i <;> simp

theorem cube_on_subgroup (φ : H →+ G) (F : (Fin j → Bool) → G → ℂ)
    (h : Fin j → G) (k : Fin j → H) (x : H) :
    mixedCubeProduct (sliced φ F h) k x =
      mixedCubeProduct F (h + (fun i => φ (k i))) (φ x) := by
  refine prod_congr rfl fun ω _ => ?_
  simp only [sliced,map_add,map_cubeShift,cube_add,add_assoc]
  rw [add_comm (cubeShift _ _) (cubeShift h ω)]

theorem supported_corner (hs : ∀ x, x ∉ Set.range φ → F (corner j) x = 0)
    (h : Fin j → G) (x : G) (hx : x ∉ Set.range φ) : mixedCubeProduct F h x = 0 := by
  apply prod_eq_zero (mem_univ (corner j))
  rw [show cubeShift h (corner j) = 0 from cubeShift_false _,add_zero,hs x hx,map_zero]

variable [Fintype G] [Fintype H]

theorem mean_subgroup (hi : Function.Injective φ)
    (V : G → ℂ) (hv : ∀ x, x ∉ Set.range φ → V x = 0) :
    (𝔼 x, V x) = ((Fintype.card H:ℂ)/Fintype.card G) * (𝔼 x, V (φ x)) := by
  have hh : (Fintype.card H:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : ∑ x, V (φ x) = ∑ x, V x :=
    Fintype.sum_of_injective φ hi _ _ hv (fun _ => rfl)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,he]
  have hg : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem random_slice (φ : H →+ G) (F : (Fin j → Bool) → G → ℂ) :
    (𝔼 h : Fin j → G, 𝔼 x, mixedCubeProduct F h (φ x)) =
      𝔼 h, mixedGowersMoment j (sliced φ F h) := by
  simp_rw [mixedGowersMoment_eq_expect_cube,cube_on_subgroup]
  conv_rhs => rw [expect_comm]
  refine Eq.trans (Fintype.expect_const (ι := Fin j → H) _).symm ?_
  exact expect_congr rfl fun k _ => (Fintype.expect_equiv
    (Equiv.addRight (fun i => φ (k i))) _ _ (fun _ => rfl)).symm

theorem subgroup_identity (hi : Function.Injective φ)
    (hs : ∀ x, x ∉ Set.range φ → F (corner j) x = 0) :
    mixedGowersMoment j F = ((Fintype.card H:ℂ)/Fintype.card G) *
      (𝔼 h, mixedGowersMoment j (sliced φ F h)) := by
  rw [mixedGowersMoment_eq_expect_cube,← random_slice,mul_expect]
  exact expect_congr rfl fun h _ => mean_subgroup hi (mixedCubeProduct F h)
    (supported_corner hs h)

end LocalCube

end
end
end Complements
