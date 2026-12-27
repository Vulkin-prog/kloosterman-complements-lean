module

public import KloostermanComplements.TwinSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging both contributions without taking another square root -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {M N S C : ℝ} {a d ℓ β ξ : ZMod p}
  {m n h : ℤ} {F G H : ZMod p → ℂ} {A B : ℤ → ℂ}

def best (M N S : ℝ) (H : ZMod p → ℂ) (ℓ : ZMod p) (h : ℤ) :=
  frac (winner (fun ξ : ZMod p => rowShare M N S (frac ξ) H (ℓ*h)))

theorem best_le (M N S : ℝ) (H : ZMod p → ℂ) (ℓ : ZMod p) (h : ℤ) (ξ : ZMod p) :
    rowShare M N S (frac ξ) H (ℓ*h) ≤ rowShare M N S (best M N S H ℓ h) H (ℓ*h) :=
  win_max (fun ζ : ZMod p => rowShare M N S (frac ζ) H (ℓ*h)) ξ

theorem cost_sum (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ) (N S : ℝ) :
    cost G H a h m l N S =
      ∑ ξ, ‖backward G a h m ξ‖^2 * portion (derivative H ((a+1)*h) l)
        (S/N) (frac ((m:ZMod p)*ξ)) l := by
  refine sum_congr rfl fun ξ _ => ?_
  unfold crossMass portion forward
  rw [← mul_sum,← sum_filter]
  simp

theorem cost_mean (hg : UnitBound G) (H : ZMod p → ℂ) (a : ZMod p) (h m : ℤ) (M N S : ℝ) :
    (𝔼 l ∈ dyad M, cost G H a h m l N S) ≤
      rowShare M N S (best M N S H (a+1) h) H ((a+1)*h) := by
  simp_rw [cost_sum]
  rw [expect_sum_comm]
  simp_rw [← mul_expect]
  refine le_trans (sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
    (best_le M N S H (a+1) h ((m:ZMod p)*ξ)) (sq_nonneg ‖backward G a h m ξ‖)) ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left share_nn (back_square hg a h m)

theorem symmetric_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ι → ℝ} {u v w : ℝ} (hv : 0 ≤ v)
    (hf : ∀ i j, f i j ≤ u + v*(g i j + g j i)) (hg : ∀ i, (𝔼 j ∈ s, g i j) ≤ w) :
    (𝔼 i ∈ s, 𝔼 j ∈ s, f i j) ≤ u + v*(w+w) := by
  have he : (𝔼 i ∈ s, 𝔼 j ∈ s, g i j) ≤ w :=
    (expect_le_expect fun i _ => hg i).trans_eq (expect_const hs w)
  refine (expect_le_expect fun i _ => expect_le_expect fun j _ => hf i j).trans ?_
  simp only [expect_add_distrib,expect_const hs,← mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add he
    (by rw [expect_comm]; exact he)) hv)

theorem edge_square (hn : 1 ≤ N) (hs : 0 < S) (hm : 2 ≤ M)
    (hg : UnitBound G) (hh : UnitBound H) (a : ZMod p) (h : ℤ) :
    (∑ n ∈ joint N h, ‖𝔼 m ∈ dyad M, edge G H a h m n‖^2) ≤
      N * (1/(2*S) + 2 * rowShare M N S (best M N S H (a+1) h) H ((a+1)*h)) := by
  have he := symmetric_mean (dyad_live hm) (f := fun m l => (mixed G H a h m l N).re)
    (g := fun m l => cost G H a h m l N S)
    (zero_le_one.trans hn) (mixed_bound hn hs hg hh a h)
    (fun m => cost_mean hg H a h m M N S)
  simp_rw [finite_cross,finite_re,expect_product]
  rw [← expect_sum_comm]
  refine le_trans (le_of_eq ?_) (he.trans_eq (by ring))
  refine expect_congr rfl fun m _ => ?_
  rw [← expect_sum_comm]
  exact expect_congr rfl fun l _ => by rw [mixed,Complex.re_sum]

end Products

end
end
end Complements
