module

public import KloostermanComplements.LargeMellin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The linear test for arbitrary absolutely integrable mixtures -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Set (ZMod p → ℂ)} {b : α → ℂ} {f : α → ZMod p → ℂ}

theorem test_integral (g : α → ZMod p → ℂ) (hg : ∀ z, Integrable (fun t => g t z) μ)
    (a : ZMod p → ℂ) :
    Peaks.test a (fun z => ∫ t, g t z ∂μ) = ∫ t, Peaks.test a (g t) ∂μ := by
  simp only [Peaks.test,Fintype.expect_eq_sum_div_card,ZMod.card]
  rw [integral_div,integral_finsetSum univ (f := fun z t => g t z * a z)
    (fun z _ => (hg z).mul_const _)]
  simp only [integral_mul_const]

theorem mixture_integral (hb : Integrable b μ)
    (hg : ∀ z, Integrable (fun t => b t*f t z) μ)
    (he : ∀ᵐ t ∂μ, f t ∈ E) :
    Mixture E (∫ t, ‖b t‖ ∂μ) (fun z => ∫ t, b t * f t z ∂μ) := by
  intro a B hB ha
  have hn := hb.norm.mul_const B
  rw [test_integral (fun t z => b t*f t z) hg a,← integral_mul_const]
  refine norm_integral_le_of_norm_le hn ?_
  exact he.mono fun t ht => mixture_mul (show f t ∈ E from ht) (b t) a B hB ha

theorem mixture_integral_of_bounded (hb : Integrable b μ)
    (hf : ∀ z, AEStronglyMeasurable (fun t => f t z) μ)
    (he : ∀ᵐ t ∂μ, f t ∈ E) (hu : ∀ f ∈ E, UnitBound f) :
    Mixture E (∫ t, ‖b t‖ ∂μ) (fun z => ∫ t, b t * f t z ∂μ) := by
  refine mixture_integral hb (fun z => ?_) he
  refine hb.norm.mono' (hb.aestronglyMeasurable.mul (hf z)) ?_
  refine he.mono fun t ht => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu (f t) ht z)

end Mellin

end
end
end Complements
