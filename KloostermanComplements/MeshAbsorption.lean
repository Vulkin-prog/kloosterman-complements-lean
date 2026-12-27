module

public import KloostermanComplements.KernelParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for quadratic factors in the displacement with two orders of decay -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

variable {P₀ : ℝ → ℂ}
variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem Parameters.absorb {h : ℤ} {Z : ℝ} (hZ : Z ≤ H * (T/X) * (C/(1+radius X T h)^4))
    (hH : H ≤ D * (1+radius X T h)^2) :
    Z ≤ D * C * meshWeight (T/X) h := by
  have hc := b₁.cpos
  have hg := b₁.radius_nn h
  refine hZ.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hH b₁.rpos.le) (by positivity)).trans_eq ?_)
  change _ = _ * (T/X/(1+radius X T h)^2)
  field_simp

theorem Parameters.absorb0 {h : ℤ} {Z : ℝ} (hD : 0 ≤ D)
    (hZ : Z ≤ D * (T/X) * (C/(1+radius X T h)^4)) :
    Z ≤ D * C * meshWeight (T/X) h :=
  b₁.absorb hZ (le_mul_of_one_le_right hD (one_le_pow₀ (by linarith [b₁.radius_nn h])))

theorem Parameters.absorb1 {h : ℤ} {Z : ℝ} (hD : 0 ≤ D)
    (hZ : Z ≤ D * radius X T h * (T/X) * (C/(1+radius X T h)^4)) :
    Z ≤ D * C * meshWeight (T/X) h :=
  b₁.absorb hZ (mul_le_mul_of_nonneg_left (by nlinarith [b₁.radius_nn h]) hD)

theorem Parameters.absorb2 {h : ℤ} {Z : ℝ} (hD : 0 ≤ D)
    (hZ : Z ≤ D * (radius X T h)^2 * (T/X) * (C/(1+radius X T h)^4)) :
    Z ≤ D * C * meshWeight (T/X) h :=
  b₁.absorb hZ (mul_le_mul_of_nonneg_left (by nlinarith [b₁.radius_nn h]) hD)

theorem Parameters.prefactor (hy : X ≤ y) :
    ‖((T/y:ℝ):ℂ)‖ ≤ T/X := by
  have ht := b₁.tpos
  have hp := b₁.xpos.trans_le hy
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos ht hp)]
  exact div_le_div_of_nonneg_left ht.le b₁.xpos hy

theorem Parameters.prefactor_step (hy : X ≤ y) :
    ‖((T/(y+1):ℝ):ℂ) - ((T/y:ℝ):ℂ)‖ ≤ 1/X * (T/X) := by
  have ht := b₁.tpos
  have hx := b₁.xpos
  have hp := hx.trans_le hy
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show T/(y+1)-T/y = -(T/((y+1)*y)) by field_simp;ring,
    abs_neg,abs_of_pos (by positivity)]
  exact (div_le_div_of_nonneg_left ht.le (mul_pos hx hx)
    (mul_le_mul (by linarith : X ≤ y+1) hy hx.le (by positivity))).trans_eq (by ring)

theorem Parameters.direct_size (hy : X ≤ y) (hy' : y ≤ 6*X) (h : ℤ) :
    ‖direct g₀ Ψ X T y h‖ ≤ B * (T/X) * (C/(1+radius X T h)^4) := by
  have hx := b₁.xpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  have ht := b₁.tpos
  have hu := b₁.radius_nn h
  rw [direct,norm_mul,norm_mul,← mul_assoc]
  by_cases hn : Ψ ((y-h)/X) = 0
  · rw [hn,norm_zero,zero_mul,zero_mul]
    positivity
  obtain ⟨hl,hr⟩ := b₁.inside hn
  exact mul_le_mul (mul_le_mul (b₁.cutoff.bounded _) (b₁.prefactor hy)
    (norm_nonneg _) hb.le) (b₁.angle_size hy hy' (by linarith) (by linarith))
    (norm_nonneg _) (by positivity)

theorem Parameters.signal_mesh (hy : X ≤ y) (hy' : y ≤ 6*X) (θ : ℝ) (h : ℤ) :
    ‖signal g₀ Ψ X T y θ h‖ ≤ B*C*meshWeight (T/X) h := by
  rw [signal,norm_mul,additive_norm,mul_one]
  exact b₁.absorb0 b₁.bpos.le (b₁.direct_size hy hy' h)

theorem Parameters.signal_sum (hy : X ≤ y) (hy' : y ≤ 6*X) (θ : ℝ) :
    Summable (signal g₀ Ψ X T y θ) ∧ ‖∑' h, signal g₀ Ψ X T y θ h‖ ≤ 4*(B*C) :=
  mesh_cap b₁.rpos b₁.rsmall (mul_nonneg b₁.bpos.le b₁.cpos.le) (b₁.signal_mesh hy hy' θ)

end FourierModel

end
end
end Complements
