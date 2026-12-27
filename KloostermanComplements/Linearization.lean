module

public import KloostermanComplements.ResponseVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of replacing the logarithmic phase by its tangent -/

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

theorem Parameters.angle_error (hy : X ≤ y) {h : ℤ} (hl : X/4 ≤ y-h) :
    |angle T y h - T*h/y| ≤ 4/T * (radius X T h)^2 := by
  have ht := b₁.tpos
  have hx := b₁.xpos
  have he := log_error hy hl hx
  rw [sub_sub_cancel] at he
  rw [angle,mul_div_assoc,← mul_sub,abs_mul,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left he ht.le).trans_eq (by unfold radius;field_simp)

theorem Parameters.tangent_error (hy : X ≤ y) (hy' : y ≤ 4*X) (h : ℤ) :
    ‖Ψ ((y-h)/X) * (((T/y:ℝ):ℂ) * (g₀ (angle T y h) - g₀ (T*h/y)))‖ ≤
      (4*B/T)*C*meshWeight (T/X) h := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  have hm := b₁.mesh h
  by_cases hn : Ψ ((y-h)/X) = 0
  · rw [hn,zero_mul,norm_zero]
    positivity
  obtain ⟨hl,hr⟩ := b₁.inside hn
  have hl' : X/4 ≤ y-h := by linarith
  have hg := b₁.angle_guard hy (by linarith) hl' (by linarith)
  have he := (b₁.decay.change (b₁.radius_nn h) hg (b₁.flat_guard hy (by linarith) h)).trans
    (mul_le_mul_of_nonneg_left (b₁.angle_error hy hl') (by positivity))
  rw [norm_mul,norm_mul,← mul_assoc]
  refine b₁.absorb2 (by positivity) ?_
  refine (mul_le_mul (mul_le_mul (b₁.cutoff.bounded _) (b₁.prefactor hy)
    (norm_nonneg _) hb.le) he (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem Parameters.plateau_error (hy : X ≤ y) (hy' : y ≤ 4*X) (h : ℤ) :
    ‖(Ψ ((y-h)/X)-1)*flatSample g₀ T y h‖ ≤ (B/T)*C*meshWeight (T/X) h := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hr := b₁.radius_nn h
  have hb := b₁.bpos
  have he : Ψ (y/X) = 1 :=
    b₁.plateau _ ⟨(one_le_div hx).mpr hy,(div_le_iff₀ hx).mpr hy'⟩
  have hg : ‖Ψ ((y-h)/X)-1‖ ≤ B/T * radius X T h := by
    rw [← he]
    refine (b₁.cutoff.lip ..).trans_eq ?_
    rw [← sub_div,show y-h-y = -(h:ℝ) by ring,abs_div,abs_neg,abs_of_pos hx,radius]
    field_simp
  rw [flatSample,norm_mul,norm_mul,← mul_assoc]
  exact b₁.absorb1 (by positivity) (mul_le_mul
    (mul_le_mul hg (b₁.prefactor hy) (norm_nonneg _) (by positivity))
    (b₁.flat_size hy (by linarith) h) (norm_nonneg _) (by positivity))

theorem Parameters.linearization (hy : X ≤ y) (hy' : y ≤ 4*X) (h : ℤ) :
    ‖direct g₀ Ψ X T y h - flatSample g₀ T y h‖ ≤
      (5*B/T)*C*meshWeight (T/X) h := by
  have he : direct g₀ Ψ X T y h - flatSample g₀ T y h =
      Ψ ((y-h)/X) * (((T/y:ℝ):ℂ) * (g₀ (angle T y h) - g₀ (T*h/y))) +
        (Ψ ((y-h)/X)-1)*flatSample g₀ T y h := by
    unfold direct flatSample
    ring
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (b₁.tangent_error hy hy' h)
    (b₁.plateau_error hy hy' h)).trans_eq (by ring))

end FourierModel

end
end
end Complements
