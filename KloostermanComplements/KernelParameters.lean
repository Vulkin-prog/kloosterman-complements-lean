module

public import KloostermanComplements.LogGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scales in the discrete response to one rational phase -/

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

structure Parameters (X T B C : ℝ) (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) : Prop where
  large : 4 ≤ X
  lower : 1 ≤ T
  upper : T < X
  cutoff : Cutoff Ψ B
  plateau : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1
  decay : Decay g C

def radius (X T : ℝ) (h : ℤ) := T/X * |(h:ℝ)|

def angle (T y : ℝ) (h : ℤ) := T * (log y - log (y-h))

def direct (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T y : ℝ) (h : ℤ) :=
  Ψ ((y-h)/X) * (((T/y:ℝ):ℂ) * g (angle T y h))

def signal (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T y θ : ℝ) (h : ℤ) :=
  direct g Ψ X T y h * additive (θ*h)

def response (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T θ : ℝ) (w : ℕ) :=
  ∑' h : ℤ, signal g Ψ X T w θ h

variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem Parameters.xpos : 0 < X := lt_of_lt_of_le (by norm_num) b₁.large
theorem Parameters.tpos : 0 < T := zero_lt_one.trans_le b₁.lower
theorem Parameters.bpos : 0 < B := zero_lt_one.trans_le b₁.cutoff.positive
theorem Parameters.cpos : 0 < C := zero_lt_one.trans_le b₁.decay.positive
theorem Parameters.rpos : 0 < T/X := div_pos b₁.tpos b₁.xpos
theorem Parameters.rsmall : T/X ≤ 1 := (div_le_one b₁.xpos).mpr b₁.upper.le
theorem Parameters.radius_nn (h : ℤ) : 0 ≤ radius X T h :=
  mul_nonneg b₁.rpos.le (abs_nonneg _)

theorem Parameters.mesh (h : ℤ) : 0 ≤ meshWeight (T/X) h :=
  div_nonneg b₁.rpos.le (sq_nonneg _)

theorem Parameters.inside (hu : Ψ (u/X) ≠ 0) : X/2 ≤ u ∧ u ≤ 5*X := by
  obtain ⟨hl,hr⟩ := b₁.cutoff.support (u/X) hu
  exact ⟨by linarith [(le_div_iff₀ b₁.xpos).mp hl],(div_le_iff₀ b₁.xpos).mp hr⟩

theorem Parameters.flat_guard (hy : X ≤ y) (hy' : y ≤ 6*X) (h : ℤ) :
    Guard (h:ℝ) (radius X T h) (T*h/y) := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hp := hx.trans_le hy
  unfold Guard radius
  split_ifs with h'
  · rw [abs_of_nonneg h']
    field_simp
    nlinarith
  rw [abs_of_neg (not_le.mp h')]
  field_simp
  nlinarith

theorem Parameters.angle_guard (hy : X ≤ y) (hy' : y ≤ 6*X) {h : ℤ}
    (hl : X/4 ≤ y-h) (hr : y-h ≤ 6*X) :
    Guard (h:ℝ) (radius X T h) (angle T y h) := by
  have hx := b₁.xpos
  have he := log_guard (hx.trans_le hy) (show 0 < y-h by linarith) hy' hr b₁.tpos
  rwa [sub_sub_cancel] at he

theorem Parameters.flat_size (hy : X ≤ y) (hy' : y ≤ 6*X) (h : ℤ) :
    ‖g₀ (T*h/y)‖ ≤ C/(1+radius X T h)^4 :=
  b₁.decay.bound _ _ (b₁.radius_nn h) (b₁.flat_guard hy hy' h).abs

theorem Parameters.angle_size (hy : X ≤ y) (hy' : y ≤ 6*X) {h : ℤ}
    (hl : X/4 ≤ y-h) (hr : y-h ≤ 6*X) :
    ‖g₀ (angle T y h)‖ ≤ C/(1+radius X T h)^4 :=
  b₁.decay.bound _ _ (b₁.radius_nn h) (b₁.angle_guard hy hy' hl hr).abs

end FourierModel

end
end
end Complements
