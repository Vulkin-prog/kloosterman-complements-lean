module

public import KloostermanComplements.WindowJensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fourth-power inequality with two separate finite averages -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}

theorem finite_star (s : Finset ι) (V : ι → ℂ) :
    star (𝔼 i ∈ s, V i) = 𝔼 i ∈ s, star (V i) := by
  simp [expect_eq_sum_div_card]

theorem finite_re (s : Finset ι) (V : ι → ℂ) :
    (𝔼 i ∈ s, V i).re = 𝔼 i ∈ s, (V i).re := by
  simp [expect_eq_sum_div_card]

theorem finite_cross (s : Finset ι) (V : ι → ℂ) :
    ‖𝔼 i ∈ s, V i‖^2 = (𝔼 a ∈ s ×ˢ s, V a.1 * star (V a.2)).re := by
  rw [Plane.re_square,finite_star,expect_mul_expect,expect_product]

theorem finite_remove (hs : s.Nonempty) (A V : ι → ℂ) (ha : ∀ i ∈ s, ‖A i‖ ≤ 1) :
    ‖𝔼 i ∈ s, A i*V i‖^2 ≤ 𝔼 i ∈ s, ‖V i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans ?_
  refine (finite_square hs _).trans (expect_le_expect fun i hi => ?_)
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)) 2

def gram (t : Finset κ) (V : ι → κ → ℂ) (z : ι × ι) :=
  𝔼 j ∈ t, V z.1 j * star (V z.2 j)

theorem gram_flip (s : Finset ι) (t : Finset κ) (V : ι → κ → ℂ) :
    (𝔼 z ∈ s ×ˢ s, ‖gram t V z‖^2) = 𝔼 y ∈ t ×ˢ t, ‖gram s (fun j i => V i j) y‖^2 := by
  simp only [gram,finite_cross,finite_re]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun z _ => ?_
  exact congrArg Complex.re (by simp only [star_mul,star_star];ring)

theorem gram_first (s : Finset ι) (t : Finset κ) (A : ι → ℂ) (V : ι → κ → ℂ) :
    (𝔼 j ∈ t, ‖𝔼 i ∈ s, A i*V i j‖^2) =
      (𝔼 z ∈ s ×ˢ s, (A z.1*star (A z.2))*gram t V z).re := by
  simp_rw [finite_cross,← finite_re]
  rw [expect_comm]
  refine congrArg Complex.re (expect_congr rfl fun z _ => ?_)
  rw [gram,mul_expect]
  exact expect_congr rfl fun j _ => by rw [star_mul];ring

theorem weighted_fourth (hs : s.Nonempty) (ht : t.Nonempty)
    {A : ι → ℂ} {B : κ → ℂ} (ha : ∀ i ∈ s, ‖A i‖ ≤ 1) (hb : ∀ j ∈ t, ‖B j‖ ≤ 1)
    (V : ι → κ → ℂ) :
    ‖𝔼 j ∈ t, B j * (𝔼 i ∈ s, A i*V i j)‖^4 ≤
      𝔼 y ∈ t ×ˢ t, ‖gram s (fun j i => V i j) y‖^2 := by
  rw [← gram_flip s t V,show 4 = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (finite_remove ht B _ hb) 2).trans ?_
  rw [gram_first]
  refine (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans ?_
  refine finite_remove (hs.product hs) _ _ ?_
  intro z hz
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  rw [norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hl)).trans (ha _ hr)

end Products

end
end
end Complements
