module

public import KloostermanComplements.SubpowerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds with arbitrary restrictions of the individual height intervals -/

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

variable {S' : ℕ → ι → Set ℝ} {ν : ι}

theorem atom_integral (c : Coefficients R Q T ι)
    (hl : l ∈ Icc 1 R) (hi : ν ∈ c.indices l) (hs : S' l ν ⊆ Mellin.window T) (z : ℕ) :
    ‖∫ t in S' l ν, c.coeff l ν t * (c.label l ν).value (z/l) * additive (t*log z)‖ ≤
      ∫ t in Mellin.window T, ‖c.coeff l ν t‖ := by
  have hc := (c.integrable l hl ν hi).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (setIntegral_mono_set hc (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hs))
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (IntegrableOn.mono_set hc hs)
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [norm_mul,additive_norm,mul_one,norm_mul,Frequency.value]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one ..)

theorem model_maximum (c : Coefficients R Q T ι) (hq : 0 ≤ Q)
    (hs : ∀ l ∈ Icc 1 R, ∀ i ∈ c.indices l, S' l i ⊆ Mellin.window T)
    (Ψ : ℝ → ℂ) (X : ℝ) (hz : 0 < z) :
    ‖c.model Ψ X S' z‖ ≤ ‖Ψ (z/X)‖ * (z.divisors.card * Q) := by
  rw [Coefficients.model,norm_mul,← sum_filter]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  let A := (Icc 1 R).filter (· ∣ z)
  have he : A ⊆ z.divisors := fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hz.ne'⟩
  have ht : ∑ _ ∈ A, Q ≤ z.divisors.card * Q := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card he) hq
  refine le_trans (sum_le_sum fun l hl => ?_) ht
  have hl' := (mem_filter.mp hl).1
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => ?_).trans (c.mass l hl'))
  exact atom_integral c hl' hi (hs _ hl' _ hi) z

theorem arbitrary_maximum (hx : 2 ≤ X) (hc : Cutoff Ψ B)
    (c : Coefficients R Q T ι) (hq : 0 ≤ Q)
    (hs : ∀ l ∈ Icc 1 R, ∀ i ∈ c.indices l, S' l i ⊆ Mellin.window T) (z : ℕ) :
    ‖c.model Ψ X S' z‖ ≤ B * (Sampling.overhead X * Q) := by
  have hp := hc.positive
  have hh := Sampling.overhead_pos X
  by_cases h : Ψ (z/X) = 0
  · rw [Coefficients.model,h,zero_mul,norm_zero]
    positivity
  have he := hc.support _ h
  have hx' : 0 < X := by linarith
  have hz : 0 < z := by
    have hu := (le_div_iff₀ hx').mp he.1
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hu)
  have hb : (z:ℝ) ≤ X^4 := by
    refine ((div_le_iff₀ hx').mp he.2).trans ?_
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 3
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) hx'.le
  exact (model_maximum c hq hs Ψ X hz).trans (mul_le_mul (hc.bounded _)
    (mul_le_mul_of_nonneg_right (Sampling.tau_le hb) hq) (by positivity) (by positivity))

end Model

end
end
end Complements
