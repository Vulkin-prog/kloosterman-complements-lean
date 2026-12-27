module

public import KloostermanComplements.Linearization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation by one at the central rational -/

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

theorem phase_one (t : ℝ) : ‖additive t - 1‖ ≤ 8* |t| := by
  have he := additive_lip t 0
  rw [Plane.Columns.additive_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem Parameters.phase_cost (hy : X ≤ y) (hy' : y ≤ 4*X) (θ : ℝ) (h : ℤ) :
    ‖signal g₀ Ψ X T y θ h - direct g₀ Ψ X T y h‖ ≤
      (8*X* |θ| *B/T)*C*meshWeight (T/X) h := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  rw [signal,← mul_sub_one,norm_mul]
  refine b₁.absorb1 (by positivity) ?_
  refine (mul_le_mul (b₁.direct_size hy (by linarith) h) (phase_one _)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_mul,radius]
  field_simp

theorem Parameters.response_error (hy : X ≤ y) (hy' : y ≤ 4*X) (θ : ℝ) :
    ‖(∑' h, signal g₀ Ψ X T y θ h) - ∑' h, flatSample g₀ T y h‖ ≤
      4*((5+8*X* |θ|)*B/T*C) := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  rw [← (b₁.signal_sum hy (by linarith) θ).1.tsum_sub (flat_sum g₀ ht (hx.trans_le hy))]
  refine (mesh_cap b₁.rpos b₁.rsmall (by positivity)
    (F := fun h => signal g₀ Ψ X T y θ h - flatSample g₀ T y h) (fun h => ?_)).2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (direct g₀ Ψ X T y h) _).trans
    ((add_le_add (b₁.phase_cost hy hy' θ h) (b₁.linearization hy hy' h)).trans_eq (by ring))

omit b₁ in
theorem central_cost (hx : 0 < X) (hr : 0 < R)
    (hR : (R:ℝ)^2 ≤ T) (hb : 0 ≤ B) (hc : 0 ≤ C) (hθ : |θ| ≤ R/X) :
    4*((5+8*X* |θ|)*B/T*C) ≤ 52*B*C/R := by
  have he : 5+8*X* |θ| ≤ 13*R := by
    have hh := (le_div_iff₀ hx).mp hθ
    have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
    linarith
  calc
    _ ≤ 4*(13*R*B/(R:ℝ)^2*C) := by gcongr
    _ = _ := by field_simp; ring

omit b₁ in
theorem central (hp : Parameters X T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hr : 0 < R) (hR : (R:ℝ)^2 ≤ T) (hθ : |θ| ≤ R/X) (hi : i ∈ sourceBand X) :
    ‖response (𝓕 w₀) Ψ X T θ i - 1‖ ≤ 52*B*C/R := by
  obtain ⟨hl,hu⟩ := (mem_sourceBand hp.xpos.le).mp hi
  have h := hp.response_error hl.le hu θ
  rw [hw.normalize hp.tpos (hp.upper.trans hl)] at h
  exact h.trans (central_cost hp.xpos hr hR hp.bpos.le hp.cpos.le hθ)

end FourierModel

end
end
end Complements
