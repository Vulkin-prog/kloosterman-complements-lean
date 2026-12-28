module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (original module path).
   The upstream notices and attributions are retained. -/
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicAssembly
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchBound
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationPower

@[expose] public section


/-! Complete sums with general composite modulus. -/

namespace Dwork.Tau

theorem prime_cubic : PrimeCubicEstimate :=
  prime_estimate_of_local Birch.norm_B_bound K3_power_bound S_power_bound

theorem cubic : CubicEstimate :=
  cubicEstimate_of_prime prime_cubic

end Dwork.Tau
