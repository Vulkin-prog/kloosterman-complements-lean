module

public import KloostermanComplements.MeshAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differences of the three weights after a simultaneous unit shift -/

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

theorem three_terms {a b c a' b' c' : ℂ} {A B C I J K : ℝ} (ha : ‖a‖ ≤ A)
    (hb : ‖b‖ ≤ B) (hb' : ‖b'‖ ≤ B) (hc' : ‖c'‖ ≤ C)
    (hi : ‖a'-a‖ ≤ I) (hj : ‖b'-b‖ ≤ J) (hk : ‖c'-c‖ ≤ K) :
    ‖a'*(b'*c')-a*(b*c)‖ ≤ I*B*C+A*J*C+A*B*K := by
  have he : a'*(b'*c')-a*(b*c) = (a'-a)*b'*c'+a*(b'-b)*c'+a*b*(c'-c) := by ring
  have ha₀ := (norm_nonneg _).trans ha
  have hb₀ := (norm_nonneg _).trans hb
  have hi₀ := (norm_nonneg _).trans hi
  have hj₀ := (norm_nonneg _).trans hj
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ?_ ?_)) ?_)
  all_goals
    simp only [norm_mul]
    gcongr

variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem Parameters.psi_step (u : ℝ) :
    ‖Ψ ((u+1)/X)-Ψ (u/X)‖ ≤ B/X := by
  refine (b₁.cutoff.lip ..).trans_eq ?_
  rw [← sub_div,add_sub_cancel_left,abs_of_pos (one_div_pos.mpr b₁.xpos)]
  ring

theorem Parameters.angle_step (hy : X ≤ y) {h : ℤ} (hu : X/4 ≤ y-h) :
    |angle T (y+1) h - angle T y h| ≤ 4/X * radius X T h := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  rw [angle,angle,show y+1-h = y-h+1 by ring,← mul_sub,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (log_shift hy hu hx) ht.le).trans_eq ?_
  rw [sub_sub_cancel,radius]
  ring

theorem Parameters.angle_change (hy : X ≤ y) (hy' : y ≤ 5*X)
    {h : ℤ} (hl : X/4 ≤ y-h) (hr : y-h ≤ 5*X) :
    ‖g₀ (angle T (y+1) h) - g₀ (angle T y h)‖ ≤
      C/(1+radius X T h)^4 * (4/X * radius X T h) := by
  have hx := b₁.large
  have hc := b₁.cpos
  have hu := b₁.radius_nn h
  have he := b₁.angle_guard (h := h) (show X ≤ y+1 by linarith)
    (by linarith) (by linarith) (by linarith)
  exact (b₁.decay.change hu he
    (b₁.angle_guard hy (by linarith) hl (by linarith))).trans
      (mul_le_mul_of_nonneg_left (b₁.angle_step hy hl) (by positivity))

theorem Parameters.in_range {h : ℤ}
    (hn : Ψ ((y-h)/X) ≠ 0 ∨ Ψ ((y+1-h)/X) ≠ 0) :
    X/4 ≤ y-h ∧ y-h ≤ 5*X := by
  have hx := b₁.large
  rcases hn with hn|hn <;> obtain ⟨hl,hr⟩ := b₁.inside hn <;> constructor <;> linarith

end FourierModel

end
end
end Complements
