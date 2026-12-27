module

public import KloostermanComplements.MellinPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic twist after restriction to the subgroup -/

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

omit [NeZero d] in
theorem twist_subsample (w : BlockSize p l d n m) (hv : Interior A K V)
    (t : ℝ) (x : ZMod m) :
    twist t V ((l*x.val:ℕ):ZMod p) = twist t (subsample m l V t) x := by
  have hl := NeZero.pos l
  rw [twist,twist,subsample,w.val hl]
  by_cases hx : x.val = 0
  · simp [hx,zero_origin hv]
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by exact_mod_cast hx),mul_add,
    additive_add,mul_assoc]

omit [NeZero d] in
theorem sub_piece (w : BlockSize p l d n m) (hv : Interior A K V)
    (hs : Front V) (t : ℝ) (χ : DirichletCharacter ℂ d) :
    padded m n (fun i : ℤ => piece l χ V t ((l*i:ℤ):ZMod p)) =
      mixedWeight w.divides (twist t (subsample m l V t)) (fun y => χ y) := by
  funext x
  have hl := NeZero.pos l
  have he : reduce w.divides x = (x.val:ZMod d) := by
    simpa only [ZMod.natCast_zmod_val] using reduce_nat w.divides x.val
  rw [padded_val w.half,mixedWeight,he,← twist_subsample w hv,
    ← Nat.cast_mul,Int.cast_natCast]
  by_cases hx : x.val < n
  · rw [ite_eq_left hx,piece,w.val hl,ite_eq_left (dvd_mul_right l x.val),
      Nat.mul_div_cancel_left _ hl]
  have hu : V ((l*x.val:ℕ):ZMod p) = 0 := by
    by_contra hn
    exact hx (sub_small w hs hn)
  rw [ite_eq_right hx,twist,hu,zero_mul,zero_mul]

omit [NeZero d] in
theorem sparse_transfer (w : BlockSize p l d n m) (hv : Interior A K V)
    (hs : Front V) (hf : Front F) (hb : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B)
    (t : ℝ) (χ : DirichletCharacter ℂ d) :
    ‖insertAt 3 (piece l χ V t) F‖ ≤ (1/l) *
      (gowersNorm 3 (mixedWeight w.divides (twist t (subsample m l V t))
        (fun y => χ y)) * B^7) := by
  let Y := initial 3 (piece l χ V t) F
  let H (ω : Fin 3 → Bool) (i : ℤ) := Y ω i
  have hh (ω : Fin 3 → Bool) (hω : ω ≠ corner 3) : Y ω = F := ite_eq_right hω
  have ho : Y (corner 3) = piece l χ V t := ite_eq_left rfl
  have he : (fun ω => padded p (l*n) (H ω)) = Y := by
    funext ω
    refine Front.rebuild (V := Y ω) ?_ w
    by_cases hw : ω = corner 3
    · rw [hw,ho]
      exact piece_front hs l χ t
    rw [hh ω hw]
    exact hf
  have hz : ∀ i ∈ block 0 (l*n), ¬ (l:ℤ) ∣ i → H (corner 3) i = 0 := by
    intro i hi h
    unfold H;rw [ho]
    exact piece_block w hi h
  have hf' : ∀ ω, ω ≠ corner 3 → ∀ i ∈ block 0 (l*n), ‖H ω i‖ ≤ B := by
    intro ω hω i _
    unfold H;rw [hh ω hω]
    exact hF _
  have ht := change_multiple w.short w.half hz hb hf'
  rw [he,show (fun i => H (corner 3) (l*i)) =
    (fun i : ℤ => piece l χ V t ((l*i:ℤ):ZMod p)) by funext i;unfold H;rw [ho],
    sub_piece w hv hs] at ht
  have hp := NeZero.pos p
  have hq : (l:ℝ)*m/p ≤ 1 := (div_le_one (by positivity : 0 < (p:ℝ))).mpr
    (by exact_mod_cast w.fit)
  refine ht.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hq))
    (mul_nonneg (gowersNorm_nonneg 2 _) (by positivity))

end Mellin

end
end
end Complements
