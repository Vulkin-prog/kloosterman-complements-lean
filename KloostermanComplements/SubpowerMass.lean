module

public import KloostermanComplements.CoefficientMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mass of the paper's coefficients with explicit subpower losses -/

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

open PrimeVariance PrimeVariance.LargeSieve
variable {L D : ℝ} {J : ℕ} {I : Finset ℕ}
variable {c e : ℕ → ℂ}
variable {Y : Series ι} {H : ℝ}
open PrimeVariance.Height (hybridConstant hybridConstant_pos)

theorem scale_index (hx : 1 ≤ X) :
    0 < index X ∧ (index X:ℝ) ≤ X^(1/600:ℝ) ∧ (index X:ℝ) ≤ X^4 := by
  have hp := zero_lt_one.trans_le hx
  have hh : (index X:ℝ) ≤ X^(1/600:ℝ) := Nat.floor_le (by positivity)
  have he : X^(1/600:ℝ) ≤ X^4 := by
    rw [← Real.rpow_natCast X 4]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  exact ⟨Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num)),hh,hh.trans he⟩

theorem scale_sequences (hx : 1 ≤ X) (hu : X^(1/5:ℝ) ≤ U)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ B) :
    SequenceBound U a (index X) (height X) B := by
  have hp := zero_lt_one.trans_le hx
  refine ⟨lt_of_lt_of_le (by positivity) hu,?_,ha⟩
  have he := (scale_index hx).2.1
  unfold Model.height
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) he 3) (by positivity)) (le_trans ?_ hu)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem mass_cost (hx : 1 ≤ X) (hu : X^(1/5:ℝ) ≤ U) (hv : X^(1/5:ℝ) ≤ V)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ B) (hb : ∀ i ∈ dyad V, ‖b i‖ ≤ B) (hB : 0 ≤ B)
    (hw : Continuous W) (hH : ∀ t, ‖W t‖ ≤ H) :
    Model.Budget (input U V a b) (index X) (height X)
      (8*hybridConstant*H * Sampling.overhead X ^ 4 * B^2) W := by
  obtain ⟨hr,_,hR⟩ := scale_index hx
  have ha' := scale_sequences hx hu ha
  have hb' := scale_sequences hx hv hb
  have hd : DivisorBound (index X) (Sampling.overhead X) := fun _ h =>
    Sampling.tau_le ((Nat.cast_le.mpr (mem_Icc.mp h).2).trans hR)
  have ht : 1 ≤ height X := Real.one_le_rpow hx (by norm_num)
  have he := mass_bound ha' hb' hB ht hd hw hH
  have hh := (Peaks.harmonic_upper (index X)).trans (Mellin.overhead_log hR hr)
  have hp := (norm_nonneg _).trans (hH 0)
  have hc := hybridConstant_pos
  have ho := Sampling.overhead_pos X
  intro l hl
  exact (he l hl).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))

theorem eventual_mass (hθ : 0 < θ) (hw : Continuous W) (hH : ∀ t, ‖W t‖ ≤ H) :
    ∀ᶠ X : ℝ in atTop, ∀ {U V : ℝ} {a b : ℤ → ℂ},
      X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      Model.Budget (input U V a b) (index X) (height X) (X^(θ/2)) W := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Sampling.absorb (8*hybridConstant*H) 4 (show 0 < θ/4 by positivity)]
    with X hx h U V a b hu hv ha hb l hl
  have hp := zero_lt_one.trans_le hx
  refine (mass_cost hx hu hv ha hb (by positivity) hw hH l hl).trans
    ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_)
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  norm_num
  ring_nf

end Model

end
end
end Complements
