module

public import KloostermanComplements.SievedMean
public import KloostermanComplements.PairMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One fixed Fourier mode averaged over all increments -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}

theorem ft_synthesis (W : ZMod p → ℂ) : ft (synthesis W) = W := by
  funext ξ
  unfold synthesis
  rw [ft_sum univ (fun α x => W α*wave α x)]
  simp [ft_mul,ft_wave]

theorem mean_derivative (g : ZMod p → ℂ) (ξ : ZMod p) :
    (𝔼 y, ‖ft (deltaPlus g y) ξ‖^2) = overlap g ξ := by
  let W (α : ZMod p) := ft g α * star (ft g (α-ξ))
  have he := (parseval (synthesis W)).symm
  rw [ft_synthesis] at he
  simp_rw [ft_horizontal]
  refine he.trans ?_
  simp only [W,overlap,norm_mul,norm_star,mul_pow]

theorem gowers_two (g : ZMod p → ℂ) :
    gowersNorm 2 g ^ 4 = ∑ α, ‖ft g α‖^2 * ‖ft g α‖^2 := by
  have he := mean_derivative g 0
  simp only [overlap,sub_zero] at he
  rw [← he]
  have hi := gowersNorm_derivative 0 g
  simp only [zero_add,gowersNorm_one] at hi
  refine hi.trans ?_
  refine expect_congr rfl fun y _ => ?_
  have hd : ft (deltaPlus g y) 0 = star (𝔼 x, diff g y x) := by
    simp only [ft,wave_zero,star_one,mul_one,pos_star,Pi.star_apply,expect_star]
  rw [hd,norm_star]
  rfl

theorem overlap_bound (g : ZMod p → ℂ) (ξ : ZMod p) :
    overlap g ξ ≤ gowersNorm 2 g ^ 4 := by
  let F (α : ZMod p) := ‖ft g α‖^2*‖ft g α‖^2
  have he : ∑ α, F (α-ξ) = ∑ α, F α := Fintype.sum_equiv (Equiv.subRight ξ) _ _ fun _ => rfl
  rw [gowers_two]
  refine le_trans ?_ (show ((∑ α, F α) + ∑ α, F (α-ξ))/2 ≤ ∑ α, F α by rw [he];linarith)
  rw [← sum_add_distrib,sum_div]
  refine sum_le_sum fun α _ => ?_
  unfold F
  nlinarith [sq_nonneg (‖ft g α‖^2-‖ft g (α-ξ)‖^2)]

theorem full_mode (g : ZMod p → ℂ) (ξ : ZMod p) :
    ∑ y, ‖ft (deltaPlus g y) ξ‖^2 ≤ p*gowersNorm 2 g ^ 4 := by
  have he := (mean_derivative g ξ).le.trans (overlap_bound g ξ)
  rw [Fintype.expect_eq_sum_div_card,ZMod.card] at he
  rw [mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast NeZero.pos p : (0:ℝ) < p)).mp he

end Products

end
end
end Complements
