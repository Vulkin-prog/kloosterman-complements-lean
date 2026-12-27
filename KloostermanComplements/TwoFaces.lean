module

public import KloostermanComplements.FreeVertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy on the two faces and a cube of derivatives -/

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

def sideEnergy (B F : ZMod p → ℂ) := 𝔼 h, 𝔼 k, ‖𝔼 x, side B F h k x‖^2

theorem face_bound (B F : ZMod p → ℂ) :
    ‖insertAt 3 B F‖^2 ≤ sideEnergy B F * gowersNorm 3 F ^ 8 := by
  let V (G : ZMod p → ℂ) (z : ZMod p × ZMod p) := 𝔼 x, side G F z.1 z.2 x
  have he := norm_expect_mul_star_sq_le (V B) (V F)
  rw [Shifts.pairs,Shifts.pairs,Shifts.pairs] at he
  rw [square_faces,← face_square,sideEnergy]
  exact he

theorem side_mean (B F : ZMod p → ℂ) :
    insertAt 2 B F = 𝔼 h, 𝔼 k, 𝔼 x, side B F h k x := by
  rw [insert_succ]
  refine expect_congr rfl fun h _ => ?_
  rw [insert_first,← expect_star,expect_mul,expect_comm (s := univ) (f := fun k x => side B F h k x)]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  refine Fintype.expect_equiv ((Equiv.addLeft x).symm) _ _ fun k => ?_
  change crossDerivative B F h x * star (multiplicativeDerivative F h k) =
    side B F h ((Equiv.addLeft x).symm k) x
  simp only [crossDerivative,multiplicativeDerivative,star_mul,star_star,side]
  have hi : x+(Equiv.addLeft x).symm k = k := (Equiv.addLeft x).apply_symm_apply k
  rw [add_right_comm x h,hi]
  ring

omit [NeZero p] in
theorem side_diff (B F : ZMod p → ℂ) (h k x z : ZMod p) :
    side B F h k (x+z) * star (side B F h k x) =
      side (deltaPlus B z) (deltaPlus F z) h k x := by
  simp only [side,deltaPlus,star_mul,star_star]
  rw [add_right_comm x z h,add_right_comm x z k,add_right_comm (x+h) z k]
  ring

theorem square_average (V : ZMod p → ℂ) :
    ‖𝔼 x, V x‖^2 = (𝔼 z, 𝔼 x, V (x+z) * star (V x)).re := by
  rw [Plane.re_square,expect_comm]
  refine congrArg Complex.re ?_
  simp_rw [← expect_mul,expect_translate]
  rw [← mul_expect,expect_star]

theorem side_difference (B F : ZMod p → ℂ) :
    sideEnergy B F = 𝔼 z, (insertAt 2 (deltaPlus B z) (deltaPlus F z)).re := by
  simp only [sideEnergy,square_average,side_diff,side_mean,expect_re]
  have he (h : ZMod p) :
      (𝔼 k, 𝔼 z, 𝔼 x, (side (deltaPlus B z) (deltaPlus F z) h k x).re) =
        𝔼 z, 𝔼 k, 𝔼 x, (side (deltaPlus B z) (deltaPlus F z) h k x).re := expect_comm _ _ _
  simp_rw [he]
  rw [expect_comm]

end Insertion

end
end
end Complements
