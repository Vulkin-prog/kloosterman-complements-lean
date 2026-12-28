module

public import KloostermanComplements.BoxClass
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicFinal
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauPrincipal
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Large
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauExponents

/-! # The unweighted input in the proof of Lemma B.1 -/

@[expose] public section
namespace Complements.RoughBox

open Dwork.Tau

/-- Uniform in the endpoints and in the two reduced classes. -/
theorem comparison_proved : ∃ C : ℝ, 0 < C ∧ Comparison C :=
  uniform_box (principal_of_cubic cubic) large

theorem rectangular (a : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X q d l U m V n W : ℕ, 2 ≤ X → 1 ≤ q →
      q.Coprime a.natAbs → (q:ℝ) ≤ (X:ℝ)^(101/200:ℝ) → U*V*W ≤ X →
      ‖disc a q d (Finset.Ioc l U) (Finset.Ioc m V) (Finset.Ioc n W)‖ ≤
        C*(X:ℝ)^(493/1000:ℝ) := by
  obtain ⟨C,hC,h⟩ := comparison_proved
  exact ⟨C,hC,fun _ _ d l _ m _ n _ hX hq ha hQ hprod =>
    h.bound hC.le hX hq ha hQ hprod d l m n⟩

end Complements.RoughBox
