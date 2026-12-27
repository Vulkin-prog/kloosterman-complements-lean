module

public import KloostermanComplements.FourierScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorb the two interval costs and transfer the approximation to the cycle -/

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

variable {Y : Series ι} {ν : ι} {P : ℕ → ℂ}

variable {s v₀ : RationalPoint}

open Sampling.Arc (count coef mode mass mode_norm)

theorem scale_price (hx : 20 ≤ X) (hp : (p:ℝ) ≤ 8000*X) (hk : 0 ≤ K)
    (he : 2*K * Sampling.overhead X ^ 2 ≤ X^(ε-θ/4)) :
    Sampling.Arc.fee p * (K * sizeBill p (index X) X (X^(θ/8))) ≤
      X^(1+(ε-(1/600:ℝ)/2)) := by
  have hx' : 1 ≤ X := by linarith
  have hp' := zero_lt_one.trans_le hx'
  have hf := fee_one p
  have hf' := Sampling.fee_le (prime_room hx hp)
  have he' : K * Sampling.Arc.fee p ^ 2 * 2 ≤ X^(ε-θ/4) := calc
    _ = 2*K * Sampling.Arc.fee p ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hf' 2)
      (by positivity)).trans he
  calc
    _ = K * Sampling.Arc.fee p ^ 2 * (X/√(index X:ℝ)) * (X^(θ/8))^2 := by
      unfold sizeBill
      ring
    _ ≤ K * Sampling.Arc.fee p ^ 2 * (2*X^(1-(1/600:ℝ)/2)) * (X^(θ/8))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_root hx')
        (by positivity)) (sq_nonneg _)
    _ ≤ X^(ε-θ/4) * X^(1-(1/600:ℝ)/2) * (X^(θ/8))^2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he' (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hp'.le,← Real.rpow_add hp',← Real.rpow_add hp']
      push_cast
      congr 1
      ring

def errorCycle (p : ℕ) [NeZero p] (X U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  convolution p U V a b - standardCycle p X U V a b W Ψ

def FourierBounds (F : ZMod p → ℂ) (X ε : ℝ) : Prop :=
  (∀ ξ, ‖circle F ξ‖ ≤ X^(1+(ε-(1/600:ℝ)/2))) ∧
  (∀ z l, l ≤ p → ∀ ξ, ‖circle (fun x => count z l x * F x) ξ‖ ≤ X^(1+(ε-(1/600:ℝ)/2))) ∧
  (∀ y, ‖ft F y‖ ≤ X^(ε-(1/600:ℝ)/2))

theorem interface (h : ∀ ξ, ‖circle F ξ‖ ≤ L)
    (hx : 0 < X) (hp : X ≤ p) (hL : Sampling.Arc.fee p * L ≤ X^(1+(ε-(1/600:ℝ)/2))) :
    FourierBounds F X ε := by
  have he : ∀ ξ, ‖circle F ξ‖ ≤ X^(1+(ε-(1/600:ℝ)/2)) :=
    fun ξ => (h ξ).trans ((le_mul_of_one_le_left
      ((norm_nonneg _).trans (h ξ)) (fee_one p)).trans hL)
  exact ⟨he, fun z _ hl ξ => (circle_interval z hl h ξ).trans hL,cycle_bound he hx hp⟩

theorem eventual_fourier (hw : WindowTest w₀) (hc : Cutoff Ψ B)
    (hΨ : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1) (he : θ/4 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {U V : ℝ} {a b : ℤ → ℂ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      FourierBounds (errorCycle p X U V a b w₀ Ψ) X ε := by
  obtain ⟨C,hg⟩ := decay_exists (𝓕 w₀)
  filter_upwards [eventually_ge_atTop (20:ℝ),
    Sampling.absorb (2*cost B C) 2 (sub_pos.mpr he)]
    with X hx h p _ U V a b h₁ h₂ huv hu hv ha hb
  have hx' : 4 ≤ X := by linarith
  have hx'' : 1 ≤ X := by linarith
  have hdata := scale_data hx'' h₁ huv hu hv ha hb
  have hpar := standard_parameters hx' hc hΨ hg
  have := hc.positive
  have := hg.positive
  have hk : 0 ≤ cost B C := by unfold cost; positivity
  obtain ⟨ht,ht'⟩ := scale_height hx''
  exact interface (hdata.circle hpar hw ht (scale_radius hx') ht')
    (by linarith) (by linarith) (scale_price hx h₂ hk h)

end FourierModel

end
end
end Complements
