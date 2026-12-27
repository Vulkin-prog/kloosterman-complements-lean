module

public import KloostermanComplements.DualSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound in terms of an arbitrary majorant for the derivative spectrum -/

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

theorem combined_cauchy {ι κ : Type*} [Fintype ι] [Fintype κ] (A D : ι → κ → ℝ) :
    (𝔼 i, ∑ k, A i k*D i k)^2 ≤ (𝔼 i, ∑ k, (A i k)^2) * (𝔼 i, ∑ k, (D i k)^2) := by
  let L (F : ι → κ → ℝ) (i : ι) := √(∑ k, (F i k)^2)
  have he (i : ι) : |∑ k, A i k*D i k| ≤ L A i*L D i := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    rw [sq_abs,mul_pow,show (L A i)^2 = ∑ k, (A i k)^2 from sq_sqrt (by positivity),
      show (L D i)^2 = ∑ k, (D i k)^2 from sq_sqrt (by positivity)]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hx : |𝔼 i, ∑ k, A i k*D i k| ≤ 𝔼 i, L A i*L D i := by
    rw [← Real.norm_eq_abs]
    refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun i _ => ?_)
    rw [Real.norm_eq_abs]
    exact he i
  have ht := expect_mul_sq_le_sq_mul_sq univ (L A) (L D)
  have hn (F : ι → κ → ℝ) (i : ι) : (L F i)^2 = ∑ k, (F i k)^2 := sq_sqrt (by positivity)
  simp_rw [hn] at ht
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ht

def Covers (B : ZMod p → ℂ) (A : ZMod p → ℝ) :=
  ∀ z ξ, ‖ft (deltaPlus B z) ξ‖ ≤ A ξ

def bill (A : ZMod p → ℝ) := ∑ ξ, (A ξ)^2

variable {A : ZMod p → ℝ}

theorem bill_nn (A : ZMod p → ℝ) : 0 ≤ bill A := sum_nonneg fun _ _ => sq_nonneg _

theorem side_le (ha : Covers B A) (F : ZMod p → ℂ) :
    sideEnergy B F ≤ 𝔼 z, ∑ ξ, A ξ * ‖ft (deltaPlus F z) ξ‖^3 := by
  rw [side_difference]
  refine expect_le_expect fun z _ => (Complex.re_le_norm _).trans
    ((square_modulus _ _).trans (sum_le_sum fun ξ _ => ?_))
  exact mul_le_mul_of_nonneg_right (ha _ _) (by positivity)

theorem one_column (A : ZMod p → ℝ) (F : ZMod p → ℂ) :
    (𝔼 z, ∑ ξ, (A ξ*‖ft (deltaPlus F z) ξ‖)^2) ≤ bill A * gowersNorm 2 F ^ 4 := by
  rw [expect_sum_comm,bill,sum_mul]
  refine sum_le_sum fun ξ _ => ?_
  simp_rw [mul_pow,← mul_expect,mean_derivative]
  exact mul_le_mul_of_nonneg_left (overlap_bound F ξ) (sq_nonneg _)

theorem cube_bill (ha : Covers B A) (F : ZMod p → ℂ) :
    sideEnergy B F ^ 2 ≤ bill A * gowersNorm 2 F ^ 4 * gowersNorm 3 F ^ 8 := by
  have he := combined_cauchy (fun z ξ => A ξ*‖ft (deltaPlus F z) ξ‖)
    (fun z ξ => ‖ft (deltaPlus F z) ξ‖^2)
  have h₁ (x y : ℝ) : x*y*y^2 = x*y^3 := by ring
  have h₂ (x : ℝ) : (x^2)^2 = x^4 := by ring
  simp_rw [h₁,h₂,derivative_fourth] at he
  have hi : 0 ≤ sideEnergy B F :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  exact (pow_le_pow_left₀ hi (side_le ha F) 2).trans (he.trans
    (mul_le_mul_of_nonneg_right (one_column A F) (pow_nonneg (gowersNorm_nonneg 2 _) _)))

theorem envelope_bound (ha : Covers B A) (F : ZMod p → ℂ) :
    ‖insertAt 3 B F‖^4 ≤ bill A * gowersNorm 2 F ^ 4 * gowersNorm 3 F ^ 24 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (face_bound B F) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (cube_bill ha F) (sq_nonneg _)).trans_eq (by ring)

end Insertion

end
end
end Complements
