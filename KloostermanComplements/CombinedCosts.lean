module

public import KloostermanComplements.MeanCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the explicit estimates with saving seven powers of U -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def coefficient (C : ℝ) (J : ℕ) :=
  4*(1176+432+216+((J:ℝ)+1)*(48*C)+J*648)

theorem coefficient_pos (hc : 0 < C) (J : ℕ) : 0 < coefficient C J := by
  unfold coefficient
  positivity

theorem coefficient_mono (hc : 0 < C) {j : ℕ} (hj : j ≤ J) :
    coefficient C j ≤ coefficient C J := by unfold coefficient;gcongr

theorem reserve_mono (hv : 1 ≤ V) {j : ℕ} (hj : j ≤ J) :
    reserve V j ≤ reserve V J := pow_le_pow_right₀ hv (by omega)

theorem allowance {X : ℝ} (hc : 0 < C) (hv : 1 ≤ V) (J : ℕ) (hx : 0 ≤ X) :
    4*((1176*reserve V J+432)*X +
      (216*X + ((J:ℝ)+1)*(48*C*X) + J*(648*X))) ≤ coefficient C J*reserve V J*X := by
  have hh : 0 ≤ 432+216+((J:ℝ)+1)*(48*C)+J*648 := by positivity
  have ht := le_mul_of_one_le_right (mul_nonneg hh hx) (reserve_one hv J)
  unfold coefficient
  linarith

variable [Fact p.Prime] {Q : Quad p}

theorem Tier.total (b : Tier Y H U h d) (hc : 0 < C) (J : ℕ)
    (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y) (hf : Sampling.Arc.fee p ≤ V) (hm : overhead M ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) (ht : U^192 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ 2*U^192) :
    perContent (Q.multiple h) (H*Y/h) (1/U^64) (span H h d)
      (Y/U^32) (labels H U T d) (C * Y^(2-rho 4)) (U^15/h) M T d J ≤
      coefficient C J*reserve V J*rate Y U := by
  have hT : (0:ℝ) < T := (by have := b.upos;positivity : 0 < U^192).trans_le ht
  have main := b.main_cost J hv hp hf hm hg
  have near := mul_le_mul_of_nonneg_left (b.band_sum hT) (Nat.cast_nonneg (α := ℝ) J)
  have far := b.distant_sum ht
  have modes := mul_le_mul_of_nonneg_left (b.modes_sum hc ht')
    (by positivity : 0 ≤ (J:ℝ)+1)
  have hh := add_le_add main (add_le_add (add_le_add far modes) near)
  refine le_trans ?_ (allowance hc hv J (rate_nonneg b.upos Y))
  rw [perContent,stepCost]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact (le_of_eq (by ring)).trans hh

end Columns

end Plane

end
end
end Complements
