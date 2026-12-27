module

public import KloostermanComplements.IntegerSquare
public import KloostermanComplements.ProductPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging displacements of bounded size in a convex region -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open scoped BigOperators

theorem Filled.transfer {ι : Type*} [Fintype ι] [Nonempty ι]
    {s : Finset Point} {L D A : ℝ} (hs : Filled s) (H : s ⊆ square L)
    (hl : 1 ≤ L) (shift : ι → Point) (hd : ∀ i, shift i ∈ square D)
    (f : Point → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ha : 0 ≤ A)
    (hb : ∀ x ∈ s, ‖𝔼 i, f (x+shift i)‖ ≤ A) :
    ‖∑ x ∈ s, f x‖ ≤ 9*L^2*A + 12*L*D := by
  let g (i : ι) := (∑ x ∈ s, f (x+shift i)) - ∑ x ∈ s, f x
  have hg (i : ι) : ‖g i‖ ≤ 12*L*D := hs.translate H hl (hd i) f hf
  have ht := (RCLike.norm_expect_le (K := ℂ) (s := univ) (f := g)).trans
    ((expect_le_expect (fun i _ => hg i)).trans_eq (Fintype.expect_const _))
  simp only [g, expect_sub_distrib, Fintype.expect_const, expect_sum_comm] at ht
  have hc : (s.card:ℝ) ≤ 9*L^2 :=
    (Nat.cast_le.mpr (card_le_card H)).trans (square_size hl)
  let C := ∑ x ∈ s, 𝔼 i, f (x+shift i)
  have hc' : ‖C‖ ≤ 9*L^2*A :=
    (bounded_sum s _ A hb).trans (mul_le_mul_of_nonneg_right hc ha)
  have hw : (∑ x ∈ s, f x) = C - (C - ∑ x ∈ s, f x) := (sub_sub_cancel C _).symm
  exact (congrArg (‖·‖) hw).le.trans ((norm_sub_le _ _).trans (add_le_add hc' ht))

end Plane

end
end
end Complements
