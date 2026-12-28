module

public import KloostermanComplements.FrameBound
public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FinalCentral

/-! # Power saving for the central products of primes -/

@[expose] public section
namespace Complements.FixedPrime
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

/-- Insert the power estimate of Section 4 in the balanced range.
The margin of 124 powers is independent of the two outer scales. -/
theorem signal_proved : AmpHyp := by
  intro a ha
  obtain ⟨D,h⟩ := Amplification.frame_power
  refine ⟨D,?_⟩
  intro A hD M N Q hm hn hq p _ _ hsize F ξ f _ hξ hf _ _ he hg
  have hs := h hD A.one A.power ha A.size hm hn hq hsize.big hsize.small hξ hf he hg
  exact hs.trans (A.mono (by decide))

theorem central_proved : @Central workingBand :=
  central_from_signal signal_proved

end
end Complements.FixedPrime
