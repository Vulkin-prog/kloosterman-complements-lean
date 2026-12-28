module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (original module path).
   The upstream notices and attributions are retained. -/
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairTeichAux
public import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ExactKl

@[expose] public section


/-! Teichmüller sum for the specific cubic connection. -/
noncomputable section

namespace Dwork.Birch

theorem pair_eval_teich (p : ℕ) [Fact p.Prime] (hp : 101 < p) {r : ℕ} (hr : 1 ≤ r)
    (a b : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ) :
    let α := teichLift p (zmodUnitInFq p 1 r a : FqSubfield p 1 r).1
    let β := teichLift p (zmodUnitInFq p 1 r b : FqSubfield p 1 r).1
    (∑ j : (FqSubfield p 1 r)ˣ, Matrix.trace
      (Iter.evalH (Pair.m (AH.theta p hp) (KMat p hp) α β)
         (teichLift p (s : FqSubfield p 1 r).1) (norm_teichLift_le_one _) r
         (teichLift p (j : FqSubfield p 1 r).1))) =
      BAt p r a b s (dworkTheta p 1) dworkTheta_one_pow_p :=
  pair_eval_teich_of_trace p hp hr (KMat p hp) (KMat_trace p hp hr) a b s

end Dwork.Birch
