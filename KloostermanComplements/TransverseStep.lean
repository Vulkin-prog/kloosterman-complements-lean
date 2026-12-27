module

public import KloostermanComplements.CentralResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A first difference in the summation variable -/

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

theorem Parameters.active (hy : X ≤ y) (hy' : y ≤ 4*X) {h : ℤ}
    (hn : Ψ ((y-h)/X) ≠ 0 ∨ Ψ ((y-↑(h+1:ℤ))/X) ≠ 0) :
    h ∈ Plane.axis (6*X) ∧ X/4 ≤ y-↑(h+1:ℤ) ∧ X/4 ≤ y-h := by
  have hx := b₁.large
  rw [mem_axis,abs_le,Int.cast_add,Int.cast_one]
  rw [Int.cast_add,Int.cast_one] at hn
  rcases hn with ha|ha <;> obtain ⟨hl,hr⟩ := b₁.inside ha <;>
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem Parameters.transverse_angle {h : ℤ} (hl : X/4 ≤ y-↑(h+1:ℤ)) (hr : X/4 ≤ y-h) :
    ‖g₀ (angle T y h) - g₀ (angle T y (h+1))‖ ≤ C*(4*T/X) := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hc := b₁.cpos
  refine (b₁.decay.uniform_change ..).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [angle,angle,← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (log_abs (by positivity) hl hr) ht.le).trans_eq ?_
  rw [Int.cast_add,Int.cast_one,show y-((h:ℝ)+1)-(y-h) = -1 by ring,abs_neg,abs_one]
  ring

theorem Parameters.transverse (hy : X ≤ y) (hy' : y ≤ 4*X) (h : ℤ) :
    ‖direct g₀ Ψ X T y h - direct g₀ Ψ X T y (h+1)‖ ≤ 5*B*C*T^2/X^2 := by
  have hb := b₁.bpos
  have hc := b₁.cpos
  have ht := b₁.tpos
  have hx := b₁.xpos
  by_cases hn : Ψ ((y-h)/X) ≠ 0 ∨ Ψ ((y-↑(h+1:ℤ))/X) ≠ 0
  · obtain ⟨_,hl,hr⟩ := b₁.active hy hy' hn
    have he := b₁.psi_step (y-↑(h+1:ℤ))
    rw [show y-↑(h+1:ℤ)+1 = y-h by push_cast;ring] at he
    have hz : ‖((T/y:ℝ):ℂ)-((T/y:ℝ):ℂ)‖ ≤ 0 := by simp
    refine (three_terms (b₁.cutoff.bounded _) (b₁.prefactor hy)
      (b₁.prefactor hy) (b₁.decay.uniform _) he hz (b₁.transverse_angle hl hr)).trans ?_
    have hl := b₁.lower
    simp only [mul_zero,zero_mul,add_zero]
    field_simp
    linarith
  push Not at hn
  simp only [direct,hn.1,hn.2,zero_mul,sub_self,norm_zero]
  positivity

theorem Parameters.outside (hy : X ≤ y) (hy' : y ≤ 4*X) {h : ℤ}
    (hn : h ∉ Plane.axis (6*X)) :
    direct g₀ Ψ X T y h = 0 ∧ direct g₀ Ψ X T y (h+1) = 0 := by
  have he := mt (fun h => (b₁.active hy hy' h).1) hn
  push Not at he
  simp only [direct,he.1,he.2,zero_mul,and_self]

end FourierModel

end
end
end Complements
