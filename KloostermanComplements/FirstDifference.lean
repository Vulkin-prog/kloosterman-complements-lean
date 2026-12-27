module

public import KloostermanComplements.ShortPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted discrete first derivative test with arbitrary zeros in the weight -/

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

variable {d f : ℕ → ℝ} {w : ℕ → ℂ} {N : ℕ}

def scaled (w : ℕ → ℂ) (d : ℕ → ℝ) (i : ℕ) := w i * reciprocal (d i)

theorem weighted_step (hd : Decay δ d) (i : ℕ) (hw : ‖w i‖ ≤ 1) :
    ‖scaled w d (i+1) - scaled w d i‖ ≤
      ‖w (i+1)-w i‖*δ⁻¹ + ‖reciprocal (d (i+1)) - reciprocal (d i)‖ := by
  rw [show scaled w d (i+1) - scaled w d i =
    (w (i+1)-w i) * reciprocal (d (i+1)) +
      w i * (reciprocal (d (i+1))-reciprocal (d i)) by unfold scaled; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd.sup _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hw)

theorem weighted_cost (hd : Decay δ d) (hw : Window N K w) :
    variation N (scaled w d) ≤ (K+7)*δ⁻¹ := by
  have he (i : ℕ) : ‖scaled w d i‖ ≤ ‖w i‖*δ⁻¹ := by
    rw [scaled,norm_mul]
    exact mul_le_mul_of_nonneg_left (hd.sup _) (norm_nonneg _)
  have ht := sum_le_sum fun i hi => weighted_step hd i (hw.bounded i hi)
  rw [sum_add_distrib,← sum_mul] at ht
  have hs := mul_le_mul_of_nonneg_right hw.smooth (inv_nonneg.mpr hd.pos.le)
  unfold variation at hs ⊢
  linarith only [he 0,he N,ht,hd.variation N,hs]

def Tracks (N : ℕ) (w : ℕ → ℂ) (f d : ℕ → ℝ) :=
  ∀ i ∈ range N, w i ≠ 0 → f (i+1) - f i = d i

theorem weighted_identity (hd : Decay δ d) (hf : Tracks N w f d) :
    (∑ i ∈ range N, w i * additive (f i)) =
      (scaled w d N * additive (f N) - scaled w d 0 * additive (f 0)) -
        ∑ i ∈ range N, (scaled w d (i+1)-scaled w d i)*additive (f (i+1)) := by
  rw [← sum_range_sub (fun i => scaled w d i * additive (f i)),← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : w i = 0
  · simp [scaled,h]
  have he : f (i+1) = f i + d i := by rw [← hf i hi h]; ring
  have hn := hd.nonzero i
  rw [he,additive_add]
  unfold scaled reciprocal
  field_simp
  ring

theorem weighted_test (hd : Decay δ d) (hw : Window N K w) (hf : Tracks N w f d) :
    ‖∑ i ∈ range N, w i * additive (f i)‖ ≤ (K+7)*δ⁻¹ := by
  rw [weighted_identity hd hf]
  refine le_trans ?_ (weighted_cost hd hw)
  refine (norm_sub_le _ _).trans ?_
  unfold variation
  rw [add_comm ‖scaled w d 0‖]
  refine add_le_add ((norm_sub_le _ _).trans_eq ?_) ((norm_sum_le _ _).trans_eq ?_)
  · simp only [norm_mul,additive_norm,mul_one]
  simp only [norm_mul,additive_norm,mul_one]

end Mellin

end
end
end Complements
