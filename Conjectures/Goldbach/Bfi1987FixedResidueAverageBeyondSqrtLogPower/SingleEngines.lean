module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (original module path).
   The upstream notices and attributions are retained. -/
public import AffineGRH.New.Main
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvry
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropSmallDivisor
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSmoothMain
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughMain
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMain
public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleInterval

@[expose] public section

-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
variable [band : Band]

theorem prime_intervals (h : Central) : SinglePrimeHyp :=
  single_prime_of_engines (New.zeros_on_line New.grh) propFouvry_proved propSmallDivisor_proved
    h TripleSmooth.lemmaTripleSmooth_proved TripleRoughMain.lemmaTripleCombined
    TripleDivisor.propTripleDivisor_proved

end Conjectures.Goldbach.Maynard11over21.Single
