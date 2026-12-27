module

public import KloostermanComplements.ShortBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Subsampling does not increase cyclic variation on this support -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

def partialJump (V : ZMod p → ℂ) (i : ℕ) :=
  ∑ j ∈ range i, ‖V ↑(j+1:ℕ) - V j‖

theorem jump_range (V : ZMod p → ℂ) : partialJump V p = jump V := by
  rw [partialJump,← Plane.Columns.Grid.val_sum (T := p)]
  simp only [jump,Nat.cast_succ,ZMod.natCast_zmod_val]

omit [NeZero p] in
theorem partial_bound (V : ZMod p → ℂ) {i j : ℕ} (h : i ≤ j) :
    ‖V j - V i‖ ≤ partialJump V j - partialJump V i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have he : partialJump V (j+1) = partialJump V j + ‖V ↑(j+1:ℕ) - V j‖ :=
      sum_range_succ _ _
    rw [he]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (V j) _).trans
      ((add_le_add le_rfl ih).trans_eq (by ring))

theorem sampled_jump (V : ZMod p → ℂ) (l m : ℕ) (h : l*m ≤ p) :
    (∑ i ∈ range m, ‖V ↑(l*(i+1):ℕ) - V ↑(l*i:ℕ)‖) ≤ jump V := by
  refine (sum_le_sum fun i _ =>
    partial_bound V (Nat.mul_le_mul_left l (Nat.le_succ i))).trans ?_
  rw [sum_range_sub (fun i => partialJump V (l*i)),mul_zero,← jump_range]
  have hi := (norm_nonneg _).trans (partial_bound V h)
  simpa only [show partialJump V 0 = 0 by simp [partialJump],sub_zero]
    using (sub_nonneg.mp hi)

omit [NeZero d] [NeZero l] [NeZero m] in
theorem sub_end (w : BlockSize p l d n m) (hv : Interior A K V)
    (hs : Front V) : V ((l*m:ℕ):ZMod p) = V 0 := by
  rcases w.fit.eq_or_lt with he|he
  · rw [he,ZMod.natCast_self]
  rw [zero_origin hv]
  by_contra ht
  have hc := hs _ ht
  rw [ZMod.val_cast_of_lt he] at hc
  have := w.lower
  omega

omit [NeZero d] [NeZero l] in
theorem sub_value (w : BlockSize p l d n m) (hv : Interior A K V)
    (hs : Front V) (t : ℝ) {i : ℕ} (hi : i ≤ m) :
    subsample m l V t i = V ((l*i:ℕ):ZMod p) * additive (t*log l) := by
  rw [subsample]
  rcases hi.eq_or_lt with rfl|hh
  · rw [ZMod.natCast_self,ZMod.val_zero,mul_zero,Nat.cast_zero,sub_end w hv hs]
  rw [ZMod.val_cast_of_lt hh]

omit [NeZero d] [NeZero l] in
theorem sub_jump (w : BlockSize p l d n m) (hv : Interior A K V)
    (hs : Front V) (t : ℝ) : jump (subsample m l V t) ≤ K := by
  rw [← jump_range,partialJump]
  refine le_trans (le_of_eq ?_) ((sampled_jump V l m w.fit).trans hv.variation)
  refine sum_congr rfl fun i hi => ?_
  rw [sub_value w hv hs t (mem_range.mp hi),sub_value w hv hs t (mem_range.mp hi).le,
    ← sub_mul,norm_mul,additive_norm,mul_one]

omit [NeZero d] in
theorem sub_interior (w : BlockSize p l d n m) (hv : Interior A K V)
    (hs : Front V) (t : ℝ) : Interior A K (subsample m l V t) := by
  have hl := NeZero.pos l
  have hL : 0 < (l:ℝ) := by positivity
  have hA := zero_lt_one.trans_le hv.scale
  refine ⟨⟨?_,?_,sub_jump w hv hs t⟩,hv.scale,?_⟩
  · intro x
    rw [subsample,norm_mul,additive_norm,mul_one]
    exact hv.unit _
  · intro x hx
    have := sub_small w hs (x := x) (left_ne_zero_of_mul hx)
    have := w.half
    omega
  intro x hx
  have hh := hv.left ((l*x.val:ℕ):ZMod p) (left_ne_zero_of_mul hx)
  rw [w.val hl,Nat.cast_mul] at hh
  apply le_of_mul_le_mul_left _ hL
  rw [← mul_div_assoc]
  exact le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast w.fit : (l:ℝ)*m ≤ p) hA.le) hh

end Mellin

end
end
end Complements
