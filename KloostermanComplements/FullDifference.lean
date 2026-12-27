module

public import KloostermanComplements.WindowDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One mode of the complete average of horizontal derivatives -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}
  {ℓ : ZMod p}

theorem spectral_moment (W : ZMod p → ℂ) :
    (𝔼 y, ‖synthesis W y‖^2) = ∑ α, ‖W α‖^2 := by
  simp_rw [expand_sq,expect_sum_comm]
  refine sum_congr rfl fun α _ => ?_
  simp_rw [← expect_re,← mul_expect,wave_mean,sub_eq_zero]
  rw [sum_eq_single α]
  · simp [Plane.re_square]
  · intro β _ hβ
    simp [Ne.symm hβ]
  simp

theorem full_mode (g : ZMod p → ℂ) (ξ : ZMod p) :
    (𝔼 y, ‖ft (deltaPlus g y) ξ‖^2) = overlap g ξ := by
  have he (y : ZMod p) : ft (deltaPlus g y) ξ =
      synthesis (fun α => ft g α * star (ft g (α-ξ))) y := ft_horizontal g ξ y
  simp_rw [he,spectral_moment]
  refine sum_congr rfl fun α _ => ?_
  rw [norm_mul,norm_star,mul_pow]

theorem gowers_two (g : ZMod p → ℂ) :
    gowersNorm 2 g ^ 4 = ∑ α, ‖ft g α‖^2 * ‖ft g α‖^2 := by
  have he := gowersNorm_derivative 0 g
  simp_rw [gowersNorm_one] at he
  have hh := full_mode g 0
  simp only [overlap,sub_zero] at hh
  refine he.trans (Eq.trans (expect_congr rfl fun y _ => ?_) hh)
  have ht (x : ZMod p) : multiplicativeDerivative g y x =
      star (deltaPlus g y x * star (wave 0 x)) := by
    simp only [multiplicativeDerivative,deltaPlus,wave_zero,star_one,mul_one,star_mul,star_star]
  simp only [ht,expect_star,norm_star,ft]

theorem overlap_bound (g : ZMod p → ℂ) (ξ : ZMod p) :
    overlap g ξ ≤ gowersNorm 2 g ^ 4 := by
  rw [gowers_two]
  let w (α : ZMod p) := ‖ft g α‖^2
  have he : ∑ α, w (α-ξ)*w (α-ξ) = ∑ α, w α*w α :=
    Fintype.sum_equiv (Equiv.addRight (-ξ)) _ _ fun α => by
      rw [Equiv.coe_addRight,sub_eq_add_neg]
  have hi := sum_le_sum (s := univ) (fun α _ =>
    (show 2*(w α*w (α-ξ)) ≤ w α*w α + w (α-ξ)*w (α-ξ) by
      nlinarith [sq_nonneg (w α-w (α-ξ))]))
  rw [← mul_sum,sum_add_distrib,he] at hi
  change (∑ α, w α*w (α-ξ)) ≤ ∑ α, w α*w α
  linarith

end Products

end
end
end Complements
