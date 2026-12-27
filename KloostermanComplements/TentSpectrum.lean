module

public import KloostermanComplements.TentCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive coefficients of the discrete tent -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
variable {n : ℕ}

def dirichlet (n : ℕ) (y : ZMod p) := ∑ i ∈ range n, wave (i:ZMod p) y

def weight (n : ℕ) (y : ZMod p) := ‖dirichlet n y‖^2 / p / n

theorem weight_nn (n : ℕ) (y : ZMod p) : 0 ≤ weight n y := by unfold weight;positivity

theorem square_dirichlet (n : ℕ) (ξ y : ZMod p) :
    (‖dirichlet n y‖^2:ℝ) * wave ξ y =
      ∑ i ∈ range n, ∑ j ∈ range n, wave ((i:ZMod p)+ξ) y * star (wave j y) := by
  rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def]
  simp only [dirichlet,star_sum,sum_mul,mul_sum,wave_add]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mean_dirichlet (n : ℕ) (ξ : ZMod p) :
    (𝔼 y, (‖dirichlet n y‖^2:ℝ) * wave ξ y) = ((overlap n ξ).card:ℂ) := by
  simp_rw [square_dirichlet,expect_sum_comm,orth]
  unfold overlap
  rw [← sum_boole,sum_product]

theorem tent_expansion (n : ℕ) (ξ : ZMod p) :
    ∑ y, (weight n y:ℂ) * wave ξ y = (tent n ξ:ℂ) := by
  rw [tent,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
    ← mean_dirichlet,Fintype.expect_eq_sum_div_card,ZMod.card,sum_div,sum_div]
  refine sum_congr rfl fun y _ => ?_
  unfold weight
  push_cast
  ring

theorem weight_mass (hn : 0 < n) (hl : n ≤ p) : ∑ y : ZMod p, weight n y = 1 := by
  apply Complex.ofReal_injective
  simpa only [wave_zero,mul_one,tent_zero hn hl,Complex.ofReal_sum] using
    tent_expansion n (0:ZMod p)

theorem tent_scaled (n : ℕ) (q : ℤ) (ξ : ZMod p) :
    ∑ y, (weight n y:ℂ) * wave ξ ((q:ZMod p)*y) = (tent n ((q:ZMod p)*ξ):ℂ) := by
  simp_rw [wave_scale,tent_expansion]

end Spectrum

end
end
end Complements
