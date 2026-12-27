module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

public import KloostermanComplements.ConvolutionApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit smooth windows for the model and a prime of the required size -/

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

def transition (u v : ℝ) : ℂ := (Real.smoothTransition u * Real.smoothTransition v : ℝ)

theorem transition_support (h : transition u v ≠ 0) : 0 < u ∧ 0 < v := by
  constructor
  · by_contra! h'
    exact h (by simp [transition,Real.smoothTransition.zero_of_nonpos h'])
  · by_contra! h'
    exact h (by simp [transition,Real.smoothTransition.zero_of_nonpos h'])

theorem transition_one (hu : 1 ≤ u) (hv : 1 ≤ v) : transition u v = 1 := by
  simp [transition,Real.smoothTransition.one_of_one_le hu,Real.smoothTransition.one_of_one_le hv]

theorem transition_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => transition (f x) (g x)) :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp hf).mul (Real.smoothTransition.contDiff.comp hg))

def core (x : ℝ) := transition (1+2*x) (1-2*x)
def apron (x : ℝ) := transition (4*x-3) (9-2*x)

theorem core_support (h : core t ≠ 0) : t ∈ Set.Icc (-1/2:ℝ) (1/2) := by
  obtain ⟨hl,hr⟩ := transition_support h
  exact ⟨by linarith,by linarith⟩

theorem apron_support (h : apron t ≠ 0) : t ∈ Set.Icc (3/4:ℝ) (9/2) := by
  obtain ⟨hl,hr⟩ := transition_support h
  exact ⟨by linarith,by linarith⟩

theorem apron_smooth : ContDiff ℝ (⊤ : ℕ∞) apron :=
  transition_smooth ((contDiff_const.mul contDiff_id).sub contDiff_const)
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem windows : Tests core apron := by
  constructor
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ h => core_support h
  · exact transition_smooth (contDiff_const.add (contDiff_const.mul contDiff_id))
      (contDiff_const.sub (contDiff_const.mul contDiff_id))
  · exact transition_one (by norm_num) (by norm_num)
  · intro t h
    obtain ⟨hl,hr⟩ := core_support h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ h => apron_support h
  · exact apron_smooth.of_le (by simp)
  · intro t h
    obtain ⟨hl,hr⟩ := apron_support h
    exact ⟨by linarith,by linarith⟩
  · rintro t ⟨hl,hr⟩
    exact transition_one (by linarith) (by linarith)

theorem cycle_exists (hx : 1 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ 4000*X < p ∧ (p:ℝ) ≤ 8000*X := by
  obtain ⟨p,hp,hl,hr⟩ := Plane.bertrand (4000*X) (by linarith)
  exact ⟨p,hp,hl,by linarith⟩

end FourierModel

end
end
end Complements
