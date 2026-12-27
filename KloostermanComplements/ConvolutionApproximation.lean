module

public import KloostermanComplements.InterfaceFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 9.1 for smooth windows, including all interval restrictions -/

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

structure Tests (W Ψ : ℝ → ℂ) : Prop where
  compact : HasCompactSupport W
  smooth : ContDiff ℝ (⊤ : ℕ∞) W
  center : W 0 = 1
  support : ∀ t, W t ≠ 0 → |t| ≤ 1
  compact_cut : HasCompactSupport Ψ
  smooth_cut : ContDiff ℝ 1 Ψ
  range : ∀ t, Ψ t ≠ 0 → t ∈ Set.Icc (1/2:ℝ) 5
  plateau : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1

theorem Tests.cutoff (h : Tests W Ψ) : ∃ B, Cutoff Ψ B :=
  cutoff_exists h.compact_cut h.smooth_cut h.range

theorem Tests.window (h : Tests W Ψ) : WindowTest (h.compact.toSchwartzMap h.smooth) :=
  ⟨h.center,h.support⟩

theorem Tests.bound (h : Tests W Ψ) : ∃ H, ∀ t, ‖W t‖ ≤ H :=
  h.compact.exists_bound_of_continuous h.smooth.continuous

structure Estimates (p : ℕ) [NeZero p] (X U V ε : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) : Prop where
  point : ∀ n : ℕ, ‖standard X U V a b W Ψ n‖ ≤ X^ε
  circle : FourierBounds (errorCycle p X U V a b W Ψ) X ε
  residual : ∀ z, ‖errorCycle p X U V a b W Ψ z‖ ≤ X^Model.tiny
  cubic : gowersNorm 3 (errorCycle p X U V a b W Ψ) ≤ X^(-Model.gain)
  published : gowersNorm 3 (errorCycle p X U V a b W Ψ) ≤ X^(-Model.wanted)
  interval : ∀ z l, l ≤ p → gowersNorm 3
    (fun x => count z l x * errorCycle p X U V a b W Ψ x) ≤ Sampling.Arc.fee p * X^(-Model.gain)

theorem approximation (h : Tests W Ψ) (hθ : 0 < θ) (ht : 12*θ < Model.tiny) (he : θ ≤ ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      Estimates p X U V ε a b W Ψ := by
  obtain ⟨B,hB⟩ := h.cutoff
  obtain ⟨H,hH⟩ := h.bound
  have hw := h.smooth.continuous
  filter_upwards [eventually_ge_atTop (1:ℝ),standard_maximum hw hH hB hθ,
    eventual_fourier h.window hB h.plateau (show θ/4 < ε by linarith),
    eventual_fourier h.window hB h.plateau (show θ/4 < Model.tiny by linarith),
    reduce_to_fourier hw hH hB hθ ht] with X hx hmax hF hsmall hG p _ U V a b hl hr huv hu hv ha hb
  have hf : FourierBounds (errorCycle p X U V a b W Ψ) X Model.tiny :=
    hsmall hl hr huv hu hv ha hb
  obtain ⟨_,hs,hc,hp,hi⟩ := hG hl hr huv hu hv ha hb rfl hf.2.2
  exact ⟨fun n => (hmax hu hv ha hb n).trans (Real.rpow_le_rpow_of_exponent_le hx he),
    hF hl hr huv hu hv ha hb,hs,hc,hp,hi⟩

theorem interval_cost :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p], (p:ℝ) ≤ 8000*X →
      Sampling.Arc.fee p * X^(-Model.gain) ≤ X^(-Model.wanted) := by
  have he : 0 < Model.gain-Model.wanted := by norm_num [Model.gain,Model.wanted]
  filter_upwards [eventually_ge_atTop (20:ℝ),Sampling.absorb 1 1 he] with X hx h p _ hp
  have hx' : 0 < X := by linarith
  rw [one_mul,pow_one] at h
  refine (mul_le_mul_of_nonneg_right ((Sampling.fee_le (prime_room hx hp)).trans h)
    (by positivity : 0 ≤ X^(-Model.gain))).trans_eq ?_
  rw [← Real.rpow_add hx',show Model.gain-Model.wanted+ -Model.gain = -Model.wanted by ring]

theorem proposition_9_1 (h : Tests W Ψ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^δ) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^δ) →
      Estimates p X U V ε a b W Ψ ∧
      ∀ z l, l ≤ p → gowersNorm 3
        (fun x => count z l x * errorCycle p X U V a b W Ψ x) ≤ X^(-Model.wanted) := by
  let θ := min ε (Model.tiny/24)
  have ht : 0 < Model.tiny := by norm_num [Model.tiny]
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : 12*θ < Model.tiny := by linarith [show θ ≤ Model.tiny/24 from min_le_right ..]
  refine ⟨θ/8,by positivity,?_⟩
  filter_upwards [approximation h hθ hθ' (min_le_left ..),interval_cost]
    with X h₁ h₂ p _ U V a b hl hr huv hu hv ha hb
  have he' := h₁ hl hr huv hu hv ha hb
  exact ⟨he',fun z _ h => (he'.interval z _ h).trans (h₂ hr)⟩

end FourierModel

end
end
end Complements
