module

public import KloostermanComplements.LogHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An eighth-power bound for a logarithmic phase in a prime or composite cyclic group -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks

variable {h k z : ZMod p}

theorem price_pairs (K t : ℝ) (p : ℕ) [NeZero p] :
    (∑ h : ZMod p, ∑ k : ZMod p, (zeroCost h + zeroCost k +
      logCost K t p* |liftStep h|⁻¹* |liftStep k|⁻¹)) =
      2*p + logCost K t p*(∑ h : ZMod p, |liftStep h|⁻¹)^2 := by
  have he : ∑ h : ZMod p, zeroCost h = 1 := by simp [zeroCost]
  simp only [sum_add_distrib,← mul_sum,← sum_mul,he,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul]
  ring

def loss (K t q : ℝ) := 2/q + 16*(9+4*K)*(1+log q)^2/|t|

theorem log_cube (hv : Interior A K V) (ht : 4* |t| *A^3 < p) (ht' : t ≠ 0) :
    gowersNorm 3 (twist t V) ^ 8 ≤ loss K t p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hc : 0 ≤ K := le_trans (sum_nonneg fun _ _ => norm_nonneg _) hv.variation
  rw [cube_order_three]
  simp only [Fintype.expect_eq_sum_div_card,ZMod.card,← sum_div]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun h _ => sum_le_sum fun k _ => log_pair hv ht ht' h k) hp.le) hp.le).trans ?_
  rw [price_pairs]
  have hs : 0 ≤ (∑ h : ZMod p, |liftStep h|⁻¹) := by positivity
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (signed_harmonic p) 2)
    (log_cost_nn hc t p)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (add_le_add (le_refl (2*(p:ℝ))) hu) hp.le) hp.le).trans_eq ?_
  unfold loss logCost
  field_simp
  ring

theorem log_or_primitive {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hd : d ∣ p) (hχ : χ.IsPrimitive) (hv : Interior A K V)
    (ht : 4* |t| *A^3 < p) (Z : ℝ) (hz : 1 ≤ Z) (h : Z ≤ d ∨ Z ≤ |t|) :
    gowersNorm 3 (mixedWeight hd (twist t V) (fun y => χ y)) ^ 8 ≤
      (d.divisors.card:ℝ) / √Z + loss K Z p + 8*d*drift (twist t V) 1 := by
  have hc : 0 ≤ K := le_trans (sum_nonneg fun _ _ => norm_nonneg _) hv.variation
  have hz' := zero_lt_one.trans_le hz
  have hu := primitive_weighted hd (twist_unit hv.unit t) hχ
  refine hu.trans (add_le_add ?_ le_rfl)
  rcases h with h|h
  · refine (min_le_right _ _).trans (le_add_of_le_of_nonneg ?_ (by unfold loss;positivity))
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr hz')
      (Real.sqrt_le_sqrt h)
  refine (min_le_left _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  refine (log_cube hv ht (abs_pos.mp (hz'.trans_le h))).trans ?_
  rw [loss,loss,abs_of_pos hz']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hz' h)

end Mellin

end
end
end Complements
