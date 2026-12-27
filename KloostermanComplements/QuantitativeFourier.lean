module

public import KloostermanComplements.ResponseSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit Fourier error estimate before choosing parameters -/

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

omit [NeZero p] in
theorem fourier_estimate (b₁ : Parameters X T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hp : 4000*X ≤ p) (hs : Source Y X A) (hr : 0 < R)
    (ht : (R:ℝ)^2 ≤ T) (hR : (R:ℝ)/X ≤ arcRadius R)
    (hl : 0 ≤ L) (hm : Minor X R ξ → Uniform Y ξ L) :
    ‖transformInput Y ξ - modelTransform p R X T w₀ Ψ Y ξ‖ ≤
      L + 120*L*B*C + A*X*(52*B*C/R) + (R:ℝ)^2 * (A*X*(90*B*C*T^2/X * (R:ℝ)^2)) := by
  rw [model_dft b₁ hw hp,← sum_filter_add_sum_filter_not (fractions R)
    (fun s => Near (ξ-rationalPoint s) (arcRadius R)),← sub_sub]
  refine (norm_sub_le ..).trans (add_le_add ?_ (b₁.distant_sum hs hr ξ))
  have := b₁.xpos
  have := b₁.bpos
  have := b₁.cpos
  have := hs.bounded
  by_cases h : Minor X R ξ
  · exact (b₁.minor_sum hs R (hm h)).trans (le_add_of_nonneg_right (by positivity))
  exact (b₁.major_sum hs hw hr ht hR h).trans (le_add_of_nonneg_left (by positivity))

theorem fee_one (p : ℕ) [NeZero p] : 1 ≤ Sampling.Arc.fee p := by
  have ht := Real.log_nonneg (by exact_mod_cast NeZero.pos p : 1 ≤ (p:ℝ))
  unfold Sampling.Arc.fee
  linarith

def cost (B C : ℝ) :=
  (1 + 120*B*C)*(16*Real.exp (2*π)) + 568*B*C

def sizeBill (p R : ℕ) (X A : ℝ) := X/√R*A^2*Sampling.Arc.fee p

theorem sizeBill_le (p : ℕ) [NeZero p] (A : ℝ) (hr : 0 < R) (hx : 0 ≤ X) :
    X/R*A^2 ≤ sizeBill p R X A := by
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have h : √(R:ℝ) ≤ (R:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hx (by positivity) h)
    (sq_nonneg A)).trans (le_mul_of_one_le_right (by positivity) (fee_one p))

theorem price_comparison (p : ℕ) [NeZero p] (A : ℝ)
    (hr : 0 < R) (hx : 0 < X) (hb : 0 < B) (hc : 0 < C) (ht : T^2 * (R:ℝ)^5 ≤ X) :
    truncationCost p R X A A + 120*truncationCost p R X A A*B*C +
      (4*A^2)*X*(52*B*C/R) + (R:ℝ)^2 * ((4*A^2)*X*(90*B*C*T^2/X * (R:ℝ)^2)) ≤
      cost B C * sizeBill p R X A := by
  have he : T^2 * (R:ℝ)^4 ≤ X/R := (le_div_iff₀ (by positivity)).mpr
    ((show T^2 * (R:ℝ)^4 * R = T^2 * (R:ℝ)^5 by ring).trans_le ht)
  have he' : (R:ℝ)^2 * ((4*A^2)*X*(90*B*C*T^2/X * (R:ℝ)^2)) ≤
      360*B*C*(X/R*A^2) := calc
    _ = 360*B*C*(T^2*(R:ℝ)^4*A^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      (by positivity)
  have hb' := mul_le_mul_of_nonneg_left (sizeBill_le p A hr hx.le)
    (show 0 ≤ 568*B*C by positivity)
  refine (add_le_add (le_refl _) he').trans ?_
  unfold cost truncationCost
  rw [add_mul]
  refine le_trans ?_ (add_le_add (le_refl _) hb')
  unfold sizeBill
  exact le_of_eq (by ring)

theorem Data.fourier (h : Data p R X U V A a b)
    (b₁ : Parameters X T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (ht : (R:ℝ)^2 ≤ T) (hR : (R:ℝ)/X ≤ arcRadius R) (he : T^2 * (R:ℝ)^5 ≤ X)
    (ξ : ℝ) :
    ‖transformInput (input U V a b) ξ -
      modelTransform p R X T w₀ Ψ (input U V a b) ξ‖ ≤ cost B C * sizeBill p R X A := by
  have := b₁.xpos
  have := h.bounded
  have := fee_one p
  refine le_trans ?_ (price_comparison p A h.positive b₁.xpos b₁.bpos b₁.cpos he)
  exact fourier_estimate b₁ hw h.large h.source h.positive ht hR
    (by unfold truncationCost; positivity) h.minor

end FourierModel

end
end
end Complements
