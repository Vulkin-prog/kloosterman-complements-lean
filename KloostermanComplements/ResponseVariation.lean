module

public import KloostermanComplements.DiagonalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A phase-independent variation bound for the discrete response -/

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

theorem Parameters.direct_step (hy : X ≤ y) (hy' : y ≤ 5*X) (h : ℤ) :
    ‖direct g₀ Ψ X T (y+1) h - direct g₀ Ψ X T y h‖ ≤
      (6*B/X)*C*meshWeight (T/X) h := by
  have hx := b₁.large
  have hx' := b₁.xpos
  have ht := b₁.tpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  have hm := b₁.mesh h
  by_cases hn : Ψ ((y-h)/X) ≠ 0 ∨ Ψ ((y+1-h)/X) ≠ 0
  · obtain ⟨hl,hr⟩ := b₁.in_range hn
    have hu : X ≤ y+1 := by linarith
    have he := b₁.psi_step (y-h)
    rw [show y-h+1 = y+1-h by ring] at he
    have hd := b₁.angle_size (h := h) hu (by linarith) (by linarith) (by linarith)
    refine (three_terms (b₁.cutoff.bounded _) (b₁.prefactor hy)
      (b₁.prefactor hu) hd he (b₁.prefactor_step hy) (b₁.angle_change hy hy' hl hr)).trans ?_
    apply b₁.absorb (H := 2*B/X+4*B/X*radius X T h)
    · exact le_of_eq (by ring)
    have ht' : 2 + 4*radius X T h ≤ 6*(1+radius X T h)^2 := by
      nlinarith [b₁.radius_nn h]
    exact (by convert mul_le_mul_of_nonneg_left ht' (div_pos hb hx').le using 1 <;> ring)
  push Not at hn
  simp only [direct,hn.1,hn.2,zero_mul,sub_self,norm_zero]
  positivity

theorem Parameters.response_step (hy : X ≤ y) (hy' : y ≤ 5*X) (θ : ℝ) :
    ‖(∑' h, signal g₀ Ψ X T (y+1) θ h) - ∑' h, signal g₀ Ψ X T y θ h‖ ≤
      24*B*C/X := by
  have hx := b₁.large
  have hx' := b₁.xpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  rw [← (b₁.signal_sum (y := y+1) (by linarith) (by linarith) θ).1.tsum_sub
    (b₁.signal_sum hy (by linarith) θ).1]
  refine (mesh_cap b₁.rpos b₁.rsmall (show 0 ≤ (6*B/X)*C by positivity)
    (F := fun h => signal g₀ Ψ X T (y+1) θ h - signal g₀ Ψ X T y θ h)
      (fun h => ?_)).2.trans_eq (by ring)
  rw [signal,signal,← sub_mul,norm_mul,additive_norm,mul_one]
  exact b₁.direct_step hy hy' h

theorem Parameters.variation (θ : ℝ) : Variation X (24*B*C) (response g₀ Ψ X T θ) := by
  have hx := b₁.large
  have hx' := b₁.xpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  refine ⟨by positivity,?_,?_⟩
  · have hl := Nat.lt_floor_add_one (4*X)
    have hu := Nat.floor_le (show 0 ≤ 4*X by positivity)
    unfold response
    push_cast
    refine (b₁.signal_sum (by linarith) (by linarith) θ).2.trans ?_
    nlinarith [mul_pos hb hc]
  intro i hi
  obtain ⟨hl,hu⟩ := (mem_sourceBand hx'.le).mp hi
  unfold response
  push_cast
  exact b₁.response_step hl.le (by linarith) θ

end FourierModel

end
end
end Complements
