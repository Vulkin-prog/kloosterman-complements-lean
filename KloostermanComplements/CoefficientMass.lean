module

public import KloostermanComplements.SpectralMass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summable weights for the output divisor and quotient -/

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

open Peaks

theorem density_norm (hD : DivisorBound R D) (hs : s ∈ bands R) :
    ‖density s‖ ≤ D * (s.1:ℝ)⁻¹ := by
  obtain ⟨hr,_,h⟩ := mem_bands.mp hs
  have hp : 0 < s.1 := (mem_Icc.mp hr).1
  have hq : 0 < s.2.modulus := Nat.pos_of_ne_zero s.2.positive.out
  have ht := Nat.mul_pos hp hq
  have hb := (FreeNumerator.phi_ratio ht).trans (hD _ (mem_Icc.mpr ⟨ht,h⟩))
  rw [density,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [Nat.cast_mul] at hb
  rwa [div_mul_eq_mul_div,mul_comm (s.2.modulus:ℝ)]

theorem scalar_le (hD : DivisorBound R D) (hs : s ∈ slots R l) :
    ‖scalar l s‖ ≤ D * Peaks.unitMass l s.1 * (l:ℝ) := by
  obtain ⟨hs,hd⟩ := mem_filter.mp hs
  rw [scalar,norm_mul,Peaks.unitMass,ite_eq_left hd]
  exact mul_le_mul (density_norm hD hs) (amplitude_norm ..) (norm_nonneg _)
    ((norm_nonneg _).trans (density_norm hD hs))

theorem coeff_le (hD : DivisorBound R D) (hs : s ∈ slots R l) (hw : Continuous W)
    (hH : ∀ t, ‖W t‖ ≤ H) (Y : Series ι) (T : ℝ) :
    amount T (coeff Y T W l s) ≤ Peaks.unitMass l s.1 * (D*l*H) * amount T (spectral Y s) := by
  refine amount_product (H := fun t => scalar l s * W (t/T)) (by fun_prop)
    (spectral_continuous Y s) (fun t => ?_) T
  rw [norm_mul]
  exact (mul_le_mul (scalar_le hD hs) (hH _) (norm_nonneg _)
    ((norm_nonneg _).trans (scalar_le hD hs))).trans_eq (by ring)

theorem coeff_total (hD : DivisorBound R D) (hd : 0 ≤ D) (hw : Continuous W)
    (hH : ∀ t, ‖W t‖ ≤ H) (Y : Series ι) (T : ℝ) (l : ℕ) :
    (∑ s ∈ slots R l, amount T (coeff Y T W l s)) ≤
      ∑ r ∈ Icc 1 R, Peaks.unitMass l r * (D*l*H) *
        ∑ f ∈ pool R, amount T (spectral Y (r,f)) := by
  have hp := (norm_nonneg _).trans (hH 0)
  have he : slots R l ⊆ Icc 1 R ×ˢ pool R :=
    (filter_subset _ _).trans (show bands R ⊆ _ from filter_subset ..)
  calc
    _ ≤ ∑ s ∈ slots R l, Peaks.unitMass l s.1 * (D*l*H) * amount T (spectral Y s) :=
      sum_le_sum fun _ hs => coeff_le hD hs hw hH Y T
    _ ≤ ∑ s ∈ Icc 1 R ×ˢ pool R, Peaks.unitMass l s.1 * (D*l*H) * amount T (spectral Y s) :=
      sum_le_sum_of_subset_of_nonneg he fun _ _ _ =>
        mul_nonneg (mul_nonneg (unitMass_nn ..) (by positivity)) (amount_nn ..)
    _ = _ := by simp only [sum_product,mul_sum]

/-- The $\ell^1$ bound before absorbing the divisor and logarithmic factors. -/
theorem mass_bound (ha : SequenceBound U a R T B) (hb : SequenceBound V b R T B)
    (hB : 0 ≤ B) (ht : 1 ≤ T) (hD : DivisorBound R D) (hw : Continuous W)
    (hH : ∀ t, ‖W t‖ ≤ H) :
    Model.Budget (input U V a b) R T
      (8*hybridConstant*H*B^2*D^3*harmonicMass R) W := by
  intro l hl
  have hp := (norm_nonneg _).trans (hH 0)
  have hc := hybridConstant_pos
  have hd := (Nat.cast_nonneg _).trans (hD _ hl)
  have hl' : 0 < l := (mem_Icc.mp hl).1
  refine (coeff_total hD hd hw hH (input U V a b) T l).trans ?_
  calc
    _ ≤ ∑ r ∈ Icc 1 R, Peaks.unitMass l r * (D*l*H) *
          (D^2 * (8*hybridConstant*B^2)) := by
      exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
        (pooled_spectral ha hb hB ht hr hD) (mul_nonneg (unitMass_nn ..) (by positivity))
    _ ≤ (↑l)⁻¹ * harmonicMass R * (D*l*H) * (D^2 * (8*hybridConstant*B^2)) := by
      rw [← sum_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (multiple_total hl' R) (by positivity)) (by positivity)
    _ = _ := by field_simp

end Model

end
end
end Complements
