module

public import KloostermanComplements.TwoTransforms
public import FreeNumerator.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The input-side sum over primitive characters for each conductor quotient -/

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
variable {Y : Series ι} {H : ℝ}

theorem spectral_restricted (Y : Series ι) (s : Band) (t : ℝ) :
    spectral Y s t = ∑ w ∈ s.1.divisors, conj (amplitude s.1 w s.2.character) *
      restricted Y w s.2 t := by
  simp only [spectral,score,divisorTrace,map_sum,restricted,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => ?_
  by_cases h : w ∣ Y.place i
  · rw [ite_eq_left h,ite_eq_left h,map_mul,Frequency.value]
    ring
  simp only [ite_eq_right h,map_zero,mul_zero,zero_mul]

theorem amplitude_norm (r l : ℕ) {d : ℕ} (χ : DC d) :
    ‖amplitude r l χ‖ ≤ l := by
  rw [amplitude,norm_mul,norm_mul,Complex.norm_natCast]
  exact (mul_le_of_le_one_right (by positivity)
    (DirichletCharacter.norm_le_one ..)).trans
      (mul_le_of_le_one_right (by positivity) (FreeNumerator.mu_bound _))

theorem spectral_norm (Y : Series ι) (T : ℝ) (s : Band) :
    amount T (spectral Y s) ≤ ∑ w ∈ s.1.divisors, (w:ℝ) * amount T (restricted Y w s.2) := by
  let G (w : ℕ) (t : ℝ) := conj (amplitude s.1 w s.2.character) * restricted Y w s.2 t
  have hc (w : ℕ) : Continuous (G w) :=
    continuous_const.mul (restricted_continuous ..)
  rw [show spectral Y s = fun t => ∑ w ∈ s.1.divisors, G w t from
    funext (spectral_restricted Y s)]
  refine (amount_sum T _ G (fun w _ => hc w)).trans ?_
  exact sum_le_sum fun w _ => amount_product continuous_const (restricted_continuous ..)
    (fun _ => by rw [Complex.norm_conj]; exact amplitude_norm ..) T

def DivisorBound (R : ℕ) (D : ℝ) := ∀ w ∈ Icc 1 R, (w.divisors.card:ℝ) ≤ D

theorem pooled_spectral (ha : SequenceBound U a R T B) (hb : SequenceBound V b R T B)
    (hB : 0 ≤ B) (ht : 1 ≤ T) (hr : r ∈ Icc 1 R) (hD : DivisorBound R D) :
    (∑ f ∈ pool R, amount T (spectral (input U V a b) (r,f))) ≤
      D^2 * (8*hybridConstant*B^2) := by
  have hc := hybridConstant_pos
  have hD' : 0 ≤ D := (Nat.cast_nonneg _).trans (hD _ hr)
  calc
    _ ≤ ∑ f ∈ pool R, ∑ w ∈ r.divisors, (w:ℝ) *
          amount T (restricted (input U V a b) w f) :=
      sum_le_sum fun f _ => spectral_norm (input U V a b) T (r,f)
    _ ≤ ∑ _ ∈ r.divisors, D * (8*hybridConstant*B^2) := by
      rw [sum_comm]
      refine sum_le_sum fun w hw => ?_
      have hw' := in_divisor_range hr hw
      have hp := Nat.pos_of_mem_divisors hw
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (restricted_total ha hb hB ht hw')
        (Nat.cast_nonneg _)).trans ?_
      rw [show (w:ℝ) * ((w.divisors.card:ℝ) * (1/w*(8*hybridConstant*B^2))) =
        w.divisors.card * (8*hybridConstant*B^2) by field_simp]
      exact mul_le_mul_of_nonneg_right (hD _ hw') (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,sq D]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD _ hr) hD') (by positivity)

end Model

end
end
end Complements
