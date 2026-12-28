module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (original module path).
   The upstream notices and attributions are retained. -/
public import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Core
public import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers

@[expose] public section


open Filter Finset Real ChenCore

namespace TwinSwitch.Sieve

noncomputable def rate (i : Fin 160) := 4 / theta i * (1 + charge i)

def ordinary (U V : ℕ) : Finset ℕ := (Ioc U V).filter Nat.Prime

def selected (I J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ J).filter (fun z => Nat.Prime (z.1 * z.2 - 2))

/-- Sieve estimate for one rectangle with an arbitrary short prime set. -/
def RectUpper : Prop :=
  ∀ i : Fin 160, ∀ η : ℝ, 0 < η →
    ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (N U V : ℕ) (I : Finset ℕ),
      binLo i ≤ t → t ≤ binHi i →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X →
      U ≤ V → 2*(V-U) ≤ U →
      (∀ r ∈ I, r.Prime ∧ N < r ∧ r ≤ 2*N) →
      ((selected I (ordinary U V)).card : ℝ) ≤
        ((I ×ˢ ordinary U V).card : ℝ) * ((rate i + η) * twinConst / log X)
        + X / (log X)^4

end TwinSwitch.Sieve
