module

public import KloostermanComplements.PowerRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 4.1 with the published constants and an enlarged range -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Filter

def eta : ℝ := 1/10^17
def nu := 5*eta/2
def sigma := 2*eta
def cRaw := 280000*eta

def BalancedBound (a : ℤ) (ν c σ : ℝ) :=
  ∀ᶠ Y : ℝ in atTop, ∀ {M N Q : ℝ} {P : ℕ} [Fact P.Prime]
    {F ξ : ℤ → ℂ} {f : ZMod P → ℂ},
    inRange Y ν M → inRange Y ν N → inRange Y ν Q →
    Model M F f → (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
    gowersNorm 3 f ≤ Y^(-c) → raw M N Q a F ξ ≤ Y^(2-σ)

variable {a : ℤ} {ν c σ ν' c' σ' δ : ℝ}

theorem inRange.widen {Y M : ℝ} (h : inRange Y ν M) (hy : 1 ≤ Y) (he : ν ≤ ν') :
    inRange Y ν' M :=
  ⟨(Real.rpow_le_rpow_of_exponent_le hy (sub_le_sub_left he 1)).trans h.1,
    h.2.trans (Real.rpow_le_rpow_of_exponent_le hy (add_le_add_right he 1))⟩

theorem BalancedBound.weaken (h : BalancedBound a ν c σ)
    (hn : ν' ≤ ν) (hc : c ≤ c') (hs : σ' ≤ σ) : BalancedBound a ν' c' σ' := by
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with Y hY hy M N Q P _ F ξ f hM hN hQ hf hi hg
  exact (hY (hM.widen hy hn) (hN.widen hy hn) (hQ.widen hy hn) hf hi
    (hg.trans (Real.rpow_le_rpow_of_exponent_le hy (neg_le_neg hc)))).trans
    (Real.rpow_le_rpow_of_exponent_le hy (sub_le_sub_left hs 2))

theorem balanced_family (ha : a ≠ 0) (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16) :
    BalancedBound a (5*δ) (492800*δ) (11*δ) := by
  filter_upwards [power_bound hd hu,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop |(a:ℝ)|)] with Y hh hx
  exact hh ha hx

/-- At the same uniformity threshold the range and the saving can both increase. -/
theorem proposition_4_1_stronger (ha : a ≠ 0) :
    BalancedBound a (125*eta/44) cRaw (25*eta/4) := by
  have he := balanced_family ha (δ := 25*eta/44)
    (by norm_num [eta]) (by norm_num [rho,eta])
  exact he.weaken (by norm_num [eta]) (by norm_num [eta,cRaw]) (by norm_num [eta])

/-- Proposition 4.1. The implicit constant can be taken to be one for all
sufficiently large Y. The field function is allowed arbitrary 1-bounded
values away from the dyad provided the order-three norm is small. -/
theorem proposition_4_1 (ha : a ≠ 0) : BalancedBound a nu cRaw sigma :=
  (proposition_4_1_stronger ha).weaken (by norm_num [nu,eta]) le_rfl (by norm_num [sigma,eta])

end Amplification

end
end
end Complements
