module

public import KloostermanComplements.DivisibleTransform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite sums and products under the height integral -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Model

open Sampling.Cubes Spectrum Products Insertion Amplification Mellin Filter
open scoped BigOperators ComplexConjugate

variable {p R : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*}
open Plane MeasureTheory
variable {q d l r i j g k w z : ℕ} {f : Frequency} {s : Band}
  {W Ψ : ℝ → ℂ} {t u v : ℝ}

open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height
variable {L D : ℝ} {J : ℕ} {I : Finset ℕ}
variable {c e : ℕ → ℂ}

def amount (T : ℝ) (H : ℝ → ℂ) := ∫ t in Mellin.window T, ‖H t‖

theorem amount_nn (T : ℝ) (H : ℝ → ℂ) : 0 ≤ amount T H :=
  integral_nonneg fun _ => norm_nonneg _

theorem amount_sum (T : ℝ) (I : Finset ι) (H : ι → ℝ → ℂ)
    (hc : ∀ i ∈ I, Continuous (H i)) :
    amount T (fun t => ∑ i ∈ I, H i t) ≤ ∑ i ∈ I, amount T (H i) := by
  have hc' : Continuous (fun t => ∑ i ∈ I, H i t) := continuous_finsetSum _ hc
  have hb : ∀ i ∈ I, Integrable (fun t => ‖H i t‖) (volume.restrict (Mellin.window T)) :=
    fun i hi => (hc i hi).norm.integrableOn_Icc
  unfold amount
  rw [← integral_finsetSum _ hb]
  exact integral_mono hc'.norm.integrableOn_Icc (integrable_finsetSum _ hb)
    fun t => norm_sum_le _ _

theorem amount_product {H G : ℝ → ℂ} (h : Continuous H) (g : Continuous G)
    (hb : ∀ t, ‖H t‖ ≤ B) (T : ℝ) :
    amount T (fun t => H t * G t) ≤ B * amount T G := by
  unfold amount
  rw [← integral_const_mul]
  exact integral_mono (h.mul g).norm.integrableOn_Icc
    (continuous_const.mul g.norm).integrableOn_Icc fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

theorem side_mean (U V T : ℝ) (d g : ℕ) (c e : ℕ → ℂ) (f : Frequency) :
    amount T (fun t => side U d c f t * side V g e f t) ≤
      energy (slab (U/d)) (ratio c) (inverseFrequency f) T +
      energy (slab (V/g)) (ratio e) (inverseFrequency f) T := by
  have hu := side_continuous U d c f
  have hv := side_continuous V g e f
  have he {F : ℝ → ℂ} (h : Continuous F) :
      Integrable (fun t => ‖F t‖^2) (volume.restrict (Mellin.window T)) :=
    (h.norm.pow 2).integrableOn_Icc
  change _ ≤ (∫ t in Mellin.window T, ‖side U d c f t‖^2) +
    ∫ t in Mellin.window T, ‖side V g e f t‖^2
  rw [← integral_add (he hu) (he hv)]
  refine integral_mono (hu.mul hv).norm.integrableOn_Icc ((he hu).add (he hv)) fun t => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖side U d c f t‖-‖side V g e f t‖),
    sq_nonneg ‖side U d c f t‖,sq_nonneg ‖side V g e f t‖]

theorem scalar_continuous (w : ℕ) : Continuous (scalarPhase w) := by
  unfold scalarPhase additive
  fun_prop

theorem scalar_norm (w : ℕ) (t : ℝ) : ‖scalarPhase w t‖ = 1/(w:ℝ) := by
  rw [scalarPhase,norm_div,additive_norm,Complex.norm_natCast]

theorem restricted_continuous (S : Series ι) (w : ℕ) (f : Frequency) :
    Continuous (restricted S w f) := by
  unfold restricted
  apply continuous_finsetSum
  intro i _
  by_cases h : w ∣ S.place i
  · simp only [ite_eq_left h,additive]
    fun_prop
  simpa only [ite_eq_right h] using (continuous_const (X := ℝ) (y := (0:ℂ)))

end Model

end
end
end Complements
