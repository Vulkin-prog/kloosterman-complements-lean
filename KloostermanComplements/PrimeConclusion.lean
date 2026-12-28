module

public import KloostermanComplements.PrimeFixed
public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleEngines
public import Windows.PrimeEstimate

/-! # Primes in a fixed residue class beyond the square root -/

@[expose] public section
namespace Complements.FixedPrime
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

theorem prime_input : @SinglePrimeHyp workingBand :=
  @prime_intervals workingBand central_proved

theorem main_terms : MainTerms := by
  filter_upwards [EHWindow.Mix.psi_bound,EHWindow.Mix.powers_bound] with X h₁ h₂ y hy
  exact ⟨h₁ y hy,h₂ y hy⟩

/-- Every level strictly below 1/2 + (137 × 21/22) × 10⁻¹⁸, with a separate
supremum in the endpoint for each modulus. -/
theorem theorem_1_2_stronger (ha : a ≠ 0) (he₀ : 0 ≤ e)
    (he : e < (1:ℝ)/2 + 2877/22000000000000000000) :
    Maximal a e (piError a) ∧ Maximal a e (error (psiAP a)) :=
  maximal_range prime_input main_terms ha he₀ (by
    norm_num [fixedLevel,narrow] at he ⊢
    exact he)

/-- Theorem 1.2 with the exponent printed in the paper. -/
theorem theorem_1_2 (ha : a ≠ 0) :
    Maximal a ((1:ℝ)/2 + 1/100000000000000000) (piError a) ∧
    Maximal a ((1:ℝ)/2 + 1/100000000000000000) (error (psiAP a)) :=
  theorem_1_2_stronger ha (by norm_num) (by norm_num)

/-- An explicit closed level. The gain over one half is thirteen times
the gain in the original statement. -/
theorem theorem_1_2_thirteen (ha : a ≠ 0) :
    Maximal a ((1:ℝ)/2 + 13/100000000000000000) (piError a) ∧
    Maximal a ((1:ℝ)/2 + 13/100000000000000000) (error (psiAP a)) :=
  theorem_1_2_stronger ha (by norm_num) (by norm_num)

end
end Complements.FixedPrime
