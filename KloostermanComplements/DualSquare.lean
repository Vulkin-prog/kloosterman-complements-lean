module

public import KloostermanComplements.TwoFaces
public import KloostermanComplements.VertexWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact mixed square in Fourier coordinates -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Insertion

open Sampling.Cubes Spectrum Products Shifts Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {j : ℕ} {B F G H V W : ZMod p → ℂ}
  {M N S C L T Y R : ℝ} {a b : ℤ → ℂ} {i k : ℤ}

theorem shifted_pair (B F : ZMod p → ℂ) (h : ZMod p) :
    (𝔼 x, crossDerivative B F h x) =
      ∑ ξ, (ft B ξ*star (ft F ξ)) * star (wave ξ h) := by
  have he := pairing B (fun x => F (x+h))
  simp_rw [ft_shift] at he
  refine he.trans (sum_congr rfl fun ξ _ => ?_)
  rw [star_mul]
  ring

theorem dual_isometry (V W : ZMod p → ℂ) :
    (𝔼 h, (∑ ξ, V ξ * star (wave ξ h)) * star (∑ η, W η * star (wave η h))) =
      ∑ ξ, V ξ * star (W ξ) := by
  simp only [star_sum,star_mul,star_star]
  simp_rw [sum_mul,expect_sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  simp_rw [mul_sum,expect_sum_comm]
  have he (η h : ZMod p) :
      V ξ * star (wave ξ h) * (wave η h * star (W η)) =
        V ξ * star (W η) * (wave η h * star (wave ξ h)) := by ring
  simp_rw [he,← mul_expect,orth]
  simp [mul_ite]

theorem square_fourier (B F : ZMod p → ℂ) :
    insertAt 2 B F =
      ∑ ξ, (ft B ξ * star (ft F ξ)) * star (ft F ξ * star (ft F ξ)) := by
  rw [insert_succ]
  have he (h : ZMod p) : multiplicativeDerivative F h = crossDerivative F F h := rfl
  simp_rw [insert_first,he,shifted_pair]
  exact dual_isometry (fun ξ => ft B ξ * star (ft F ξ)) (fun ξ => ft F ξ * star (ft F ξ))

theorem square_modulus (B F : ZMod p → ℂ) :
    ‖insertAt 2 B F‖ ≤ ∑ ξ, ‖ft B ξ‖*‖ft F ξ‖^3 := by
  rw [square_fourier]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun ξ _ => ?_)
  simp only [norm_mul,norm_star];ring

theorem derivative_fourth (F : ZMod p → ℂ) :
    (𝔼 z, ∑ ξ, ‖ft (deltaPlus F z) ξ‖^4) = gowersNorm 3 F ^ 8 := by
  have he (z : ZMod p) : (∑ ξ, ‖ft (deltaPlus F z) ξ‖^4) =
      gowersNorm 2 (multiplicativeDerivative F z) ^ 4 := by
    have hh : deltaPlus F z = star (multiplicativeDerivative F z) := by
      funext x
      simp only [deltaPlus,Pi.star_apply,multiplicativeDerivative,star_mul,star_star]
    rw [← star_two (multiplicativeDerivative F z),gowers_two,← hh]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  exact (gowersNorm_derivative 1 F).symm

end Insertion

end
end
end Complements
