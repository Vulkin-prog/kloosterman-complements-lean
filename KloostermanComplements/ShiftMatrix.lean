module

public import KloostermanComplements.CyclicTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Fourier bound for a matrix of translated values -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Spectrum Shifts Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q] {V W : ZMod q → ℂ} {ν : ℝ}

def pairingShift (V W : ZMod q → ℂ) (t : ZMod q) :=
  𝔼 x, V (x-t)*W x

theorem flip_ft (V : ZMod q → ℂ) (x ξ : ZMod q) :
    (𝔼 t, V (x-t)*star (wave ξ t)) = ft V (-ξ) * star (wave ξ x) := by
  rw [ft,expect_mul]
  refine Fintype.expect_equiv ((Equiv.neg _).trans (Equiv.addLeft x)) _ _ fun t => ?_
  change V (x-t)*star (wave ξ t) =
    V (x + -t)*star (wave (-ξ) (x + -t))*star (wave ξ x)
  rw [← sub_eq_add_neg,wave_neg,star_star]
  rw [show wave ξ (x-t) = wave ξ x * star (wave ξ t) by
    rw [wave_comm,wave_sub,wave_comm x,wave_comm t]]
  rw [show V (x-t)*(wave ξ x*star (wave ξ t))*star (wave ξ x) =
    V (x-t)*star (wave ξ t)*(wave ξ x*star (wave ξ x)) by ring,wave_diag,mul_one]

theorem pairing_ft (V W : ZMod q → ℂ) (ξ : ZMod q) :
    ft (pairingShift V W) ξ = ft V (-ξ) * ft W ξ := by
  rw [ft]
  simp_rw [pairingShift,expect_mul]
  rw [expect_comm,show ft W ξ = 𝔼 x, W x * star (wave ξ x) from rfl,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [show ft V (-ξ) * (W x * star (wave ξ x)) =
    (ft V (-ξ)*star (wave ξ x))*W x by ring,← flip_ft,expect_mul]
  exact expect_congr rfl fun t _ => by ring

theorem pairing_energy (hp : ∀ ξ, ‖ft V ξ‖ ≤ ν) (W : ZMod q → ℂ) :
    (𝔼 t, ‖pairingShift V W t‖^2) ≤ ν^2 * (𝔼 x, ‖W x‖^2) := by
  rw [← parseval,← parseval,mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [pairing_ft,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp _) 2) (sq_nonneg _)

end LocalCube

end
end
end Complements
