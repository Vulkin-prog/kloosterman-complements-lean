module

public import KloostermanComplements.KernelSlots
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating a fixed conductor and divisor slot -/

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
variable {D : Series ι}

theorem spectral_continuous (D : Series ι) (s : Band) : Continuous (spectral D s) := by
  unfold spectral additive
  fun_prop

theorem coeff_continuous (hw : Continuous W) (D : Series ι) (T : ℝ) (l : ℕ) (s : Band) :
    Continuous (coeff D T W l s) := by
  exact Continuous.mul (by fun_prop) (spectral_continuous D s)

def build (hw : Continuous W) (hb : Budget D R T Q W) : Coefficients R Q T Band where
  indices := slots R
  label _ s := s.2
  coeff := coeff D T W
  conductors _ _ _ hs := slot_conductor hs
  integrable l _ s _ := (coeff_continuous hw D T l s).integrableOn_Icc
  mass := hb

theorem slot_phase (z w : ℕ) (t : ℝ) :
    additive (t*(log z-log w)) = additive (-(t*log w)) * additive (t*log z) := by
  rw [← additive_add]
  congr 1
  ring

def slotWeight (D : Series ι) (l z : ℕ) (s : Band) (i : ι) :=
  D.amount i / (D.place i:ℂ) * (scalar l s * conj (score s (D.place i)) * s.2.value (z/l))

theorem slot_phase_sum (D : Series ι) (T : ℝ) (W : ℝ → ℂ) (l z : ℕ) (s : Band) (t : ℝ) :
    coeff D T W l s t * s.2.value (z/l) * additive (t*log z) =
      ∑ i ∈ D.support, slotWeight D l z s i *
        (W (t/T) * additive (t*(log z-log (D.place i)))) := by
  simp only [coeff,spectral,mul_sum,sum_mul,slot_phase,slotWeight]
  exact sum_congr rfl fun _ _ => by ring

theorem slot_integral (hw : Continuous W) (D : Series ι) (T : ℝ) (l z : ℕ) (s : Band) :
    (∫ t in window T, coeff D T W l s t * s.2.value (z/l) * additive (t*log z)) =
      ∑ i ∈ D.support, slotWeight D l z s i *
        arch T W (log z-log (D.place i)) := by
  simp_rw [slot_phase_sum]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul ..
  intro i _
  apply Continuous.integrableOn_Icc
  unfold additive
  fun_prop

/-- Both expansions agree identically. No range condition, coprimality between
the level and the conductor quotient, or estimate for the kernel is needed. -/
theorem smooth_model (hw : Continuous W) (hb : Budget D R T Q W)
    (Ψ : ℝ → ℂ) (X : ℝ) (z : ℕ) :
    smooth D R X T W Ψ z =
      (build hw hb).model Ψ X (fun _ _ => window T) z := by
  unfold smooth Coefficients.model
  congr 1
  simp only [build,kernel_slots,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : l ∣ z
  · simp only [ite_eq_left h,mul_sum,sum_mul,slot_integral hw,slotWeight]
    rw [sum_comm]
  simp only [ite_eq_right h,mul_zero,zero_mul,sum_const_zero]

end Model

end
end
end Complements
