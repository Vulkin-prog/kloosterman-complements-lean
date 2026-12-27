module

public import KloostermanComplements.AbsorbInsert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaling the two sequences and the seven free vertices -/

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

def attenuate {α : Type*} (L : ℝ) (g : α → ℂ) (x : α) := (L:ℂ)⁻¹ * g x

theorem attenuate_unit {α : Type*} {g : α → ℂ} {x : α}
    (hl : 0 < L) (hg : ‖g x‖ ≤ L) : ‖attenuate L g x‖ ≤ 1 := by
  rw [attenuate,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  exact (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hl.le)).trans_eq (inv_mul_cancel₀ hl.ne')

theorem attenuate_two (hl : 1 ≤ L) (F : ZMod p → ℂ) :
    gowersNorm 2 (attenuate L F) ≤ gowersNorm 2 F := by
  have hp : 0 < L := by linarith
  unfold attenuate
  rw [gowersNorm_const_mul 1,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_of_le_one_left (gowersNorm_nonneg 1 _) (inv_le_one_of_one_le₀ hl)

theorem attenuate_conv (p : ℕ) (M N L : ℝ) (a b : ℤ → ℂ) (x : ZMod p) :
    convolution p M N (attenuate L a) (attenuate L b) x =
      ((L:ℂ)⁻¹)^2 * convolution p M N a b x := by
  simp only [convolution,mul_sum,attenuate]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  split <;> ring

theorem attenuate_remainder (L : ℝ) (F : ZMod p → ℂ) (x : ZMod p) :
    remainder (attenuate L F) x = ((L:ℂ)⁻¹)^7 * remainder F x := by
  simp only [remainder,mul_expect]
  refine expect_congr rfl fun u _ => expect_congr rfl fun v _ => expect_congr rfl fun y _ => ?_
  have h : star ((L:ℂ)⁻¹) = ((L:ℂ)⁻¹) := by simp [Complex.star_def]
  simp only [seven,attenuate,star_mul,h]
  ring

theorem rescale_origin (hl : 0 < L) (M N : ℝ) (a b : ℤ → ℂ) (F : ZMod p → ℂ) :
    ‖insertAt 3 (convolution p M N a b) F‖ =
      L^9 * ‖insertAt 3 (convolution p M N (attenuate L a) (attenuate L b)) (attenuate L F)‖ := by
  have he : insertAt 3 (convolution p M N (attenuate L a) (attenuate L b)) (attenuate L F) =
      ((L:ℂ)⁻¹)^9 * insertAt 3 (convolution p M N a b) F := by
    rw [expose_origin,expose_origin,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    rw [attenuate_conv,attenuate_remainder]
    ring
  rw [he,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,
    inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 9 hl.ne'),one_mul]

theorem fourier_two (F : ZMod p → ℂ) (hf : ∀ x, ‖F x‖ ≤ L) (hg : ∀ ξ, ‖ft F ξ‖ ≤ R) :
    gowersNorm 2 F ^ 4 ≤ R^2 * L^2 := by
  rw [gowers_two]
  calc
    _ ≤ ∑ ξ, R^2 * ‖ft F ξ‖^2 := by
      refine sum_le_sum fun ξ _ => ?_
      rw [show (4:ℕ) = 2+2 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg ξ) 2)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,parseval]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (expect_le_expect fun x _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hf x) 2).trans_eq (Fintype.expect_const _)

end Insertion

end
end
end Complements
