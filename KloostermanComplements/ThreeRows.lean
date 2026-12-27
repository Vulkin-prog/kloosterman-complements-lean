module

public import KloostermanComplements.WeightedTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corollary 5.2 and a uniform little-o version -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

open Filter

variable {ι κ τ : Type*}

theorem corollary_5_2_stronger {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {M b : ℝ} (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b),
      Z^49 ≤ M → tripleMass A X Y (Z^47/M^2) ≤ ε*(M^3/Z) := by
  let C := max 4 (2/ε)
  have hc : 4 ≤ C := le_max_left _ _
  have hp : 0 < C := by linarith
  have hh : 2 ≤ C*ε := (div_le_iff₀ he).mp (le_max_right _ _)
  filter_upwards [eventual_threshold (show 1 ≤ C by linarith)] with Z hz M b A X Y hm
  have hz' := zero_lt_one.trans_le hz.one
  have hm' := zero_lt_one.trans_le (hz.marker hm)
  refine (triple_bound A X Y hc hz hm le_rfl).trans ?_
  calc
    _ ≤ C*ε*M^3/(C*Z) := by gcongr
    _ = _ := by field_simp

theorem corollary_5_2 :
    ∀ᶠ Z : ℝ in atTop, ∀ {M b : ℝ} (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b),
      Z^100 ≤ M → tripleMass A X Y (Z^87/M^2) ≤ M^3/Z := by
  filter_upwards [eventual_threshold (by norm_num : (1:ℝ) ≤ 4)] with Z hz M b A X Y hm
  have hu := (pow_le_pow_right₀ hz.one (by decide : 49 ≤ 100)).trans hm
  have hz' := zero_lt_one.trans_le hz.one
  have hm' := zero_lt_one.trans_le (hz.marker hu)
  have ht := div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hz.one (by decide : 47 ≤ 87)) (sq_nonneg M)
  exact (triple_bound A X Y le_rfl hz hu ht).trans (by field_simp;norm_num)

end Rows

end
end
end Complements
