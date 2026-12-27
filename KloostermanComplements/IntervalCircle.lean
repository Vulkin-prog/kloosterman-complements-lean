module

public import KloostermanComplements.CircleFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp interval cutoffs for the unnormalized transform on the entire circle -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

variable {Y : Series ι} {ν : ι} {P : ℕ → ℂ}

variable {s v₀ : RationalPoint}

open Sampling.Arc (count coef mode mass mode_norm)

theorem circle_cut (F : ZMod p → ℂ) (z : ZMod p) (l : ℕ) (ξ : ℝ) :
    circle (fun x => count z l x * F x) ξ =
      ∑ y, coef z l y * circle F (ξ+frac y) := by
  simp only [circle,Sampling.Arc.inversion,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mode_formula,neg_add,add_mul,additive_add]
  ring

theorem circle_interval (z : ZMod p) (hl : l ≤ p) (h : ∀ ξ, ‖circle F ξ‖ ≤ L)
    (ξ : ℝ) : ‖circle (fun x => count z l x * F x) ξ‖ ≤ Sampling.Arc.fee p * L := by
  rw [circle_cut]
  have hl' := (norm_nonneg _).trans (h ξ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass z hl) hl')
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun y _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem cycle_bound (h : ∀ ξ, ‖circle F ξ‖ ≤ X ^ (1+θ)) (hx : 0 < X)
    (hp : X ≤ p) (x : ZMod p) : ‖ft F x‖ ≤ X^θ := by
  rw [cycle_sample,norm_div,Complex.norm_natCast,div_le_iff₀ (hx.trans_le hp)]
  refine (h _).trans ?_
  rw [Real.rpow_add hx,Real.rpow_one,mul_comm X]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem Data.circle (h : Data p R X U V A a b)
    (b₁ : Parameters X T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (ht : (R:ℝ)^2 ≤ T) (hR : (R:ℝ)/X ≤ arcRadius R) (he : T^2 * (R:ℝ)^5 ≤ X)
    (ξ : ℝ) :
    ‖circle (convolution p U V a b -
      (fun x => smooth (input U V a b) R X T w₀ Ψ x.val)) ξ‖ ≤ cost B C * sizeBill p R X A := by
  have hp : 4*(U*V) < p := by linarith [h.product,h.large,h.one]
  rw [circle_sub,circle_input (zero_lt_one.trans_le h.one_left)
    (zero_lt_one.trans_le h.one_right) hp,circle_model]
  exact h.fourier b₁ hw ht hR he ξ

end FourierModel

end
end
end Complements
