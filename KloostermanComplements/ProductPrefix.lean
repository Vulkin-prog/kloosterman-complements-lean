module

public import KloostermanComplements.MovingPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sharp cutoff on the product in either order -/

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

def partialRectangle (U V ξ : ℝ) (c e : ℕ → ℂ) (w : ℕ) :=
  ∑ i ∈ slab U, ∑ j ∈ slab V,
    if i*j ≤ w then c i * e j * additive (ξ*i*j) else 0

theorem partial_comm (U V ξ : ℝ) (c e : ℕ → ℂ) (w : ℕ) :
    partialRectangle U V ξ c e w = partialRectangle V U ξ e c w := by
  rw [partialRectangle,partialRectangle,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [Nat.mul_comm i j,mul_comm (c i),mul_right_comm ξ]

omit [NeZero p] in
theorem partial_prefix (hu : 0 ≤ U) (hv : 0 ≤ V) (hp : 2*V < p)
    (ξ : ℝ) (c e : ℕ → ℂ) (w : ℕ) :
    partialRectangle U V ξ c e w =
      prefixSum U V ξ c e (fun i => min p (w/i+1)) := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := slab_pos hu hi
  have hj' : j < p := by exact_mod_cast ((slab_block hv _ hj).2.trans_lt hp)
  have he : j < min p (w/i+1) ↔ i*j ≤ w := by
    rw [lt_min_iff,and_iff_right hj',Nat.lt_succ_iff,Nat.le_div_iff_mul_le hi',Nat.mul_comm j i]
  simp only [he]

theorem Minor.partial_right (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : U ≤ V) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) (he : ∀ j ∈ slab V, ‖e j‖ ≤ B)
    (hp : 2*V < p) (w : ℕ) :
    ‖partialRectangle U V ξ c e w‖ ≤ truncationCost p R (U*V) A B := by
  have hu' := (Nat.cast_nonneg _).trans hu
  have hv' := hu'.trans hv
  rw [partial_prefix hu' hv' hp]
  exact hξ.moving_prefix hr hu hv ha hb hc he (fun _ _ => min_le_left ..)
    (fun _ hj => by exact_mod_cast ((slab_block hv' _ hj).2.trans_lt hp))

theorem Minor.partial_bound (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : (R:ℝ) ≤ V) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) (he : ∀ j ∈ slab V, ‖e j‖ ≤ B)
    (hp : 2*U < p) (hp' : 2*V < p) (w : ℕ) :
    ‖partialRectangle U V ξ c e w‖ ≤ truncationCost p R (U*V) A B := by
  rcases le_total U V with h|h
  · exact hξ.partial_right hr hu h ha hb hc he hp' w
  rw [mul_comm U V] at hξ ⊢
  rw [partial_comm]
  exact (hξ.partial_right hr hv h hb ha he hc hp w).trans_eq (by unfold truncationCost;ring)

theorem Minor.neg (hξ : Minor X R ξ) : Minor X R (-ξ) := by
  intro d hd n
  have h := hξ d hd (-n)
  rw [Int.cast_neg,neg_div,sub_neg_eq_add] at h
  rw [neg_sub_left,abs_neg,add_comm]
  exact h

end FourierModel

end
end
end Complements
