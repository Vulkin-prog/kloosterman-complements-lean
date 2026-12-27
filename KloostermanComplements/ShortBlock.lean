module

public import KloostermanComplements.LogDrift
public import KloostermanComplements.PeriodBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common short block for restricting a sparse vertex -/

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

structure BlockSize (p l d n m : ℕ) : Prop where
  cover : p ≤ 8*(l*n)
  half : 2*n ≤ m
  fit : l*m ≤ p
  lower : p ≤ 2*(l*m)
  divides : d ∣ m

omit [NeZero p] in
theorem part_block {b : ℕ} (hb : 0 < b) (hs : 2*b ≤ p) :
    b*(p/b) ≤ p ∧ p ≤ 2*(b*(p/b)) := by
  have he := Nat.mod_add_div p b
  have hi := Nat.mod_lt p hb
  omega

omit [NeZero p] in
theorem block_size (hs : 8*(l*d) ≤ p) :
    ∃ (m : ℕ) (_hm : NeZero m) (n : ℕ), BlockSize p l d n m := by
  have hl := NeZero.pos l
  have hd := NeZero.pos d
  let m := d*(p/(l*d))
  let n := p/(4*l)
  have he : l ≤ l*d := by simpa using Nat.mul_le_mul_left l hd
  have hg := part_block (b := l*d) (by positivity) (p := p) (by omega)
  have hw := part_block (b := 4*l) (by positivity) (p := p) (by omega)
  have hm : l*m ≤ p ∧ p ≤ 2*(l*m) := by simpa only [m,← mul_assoc] using hg
  have hn : 4*(l*n) ≤ p ∧ p ≤ 8*(l*n) := by
    unfold n
    rw [← mul_assoc,← mul_assoc]
    constructor
    · exact hw.1
    refine le_trans hw.2 (le_of_eq ?_)
    ring
  have hp : 0 < p := by omega
  have h₀ : m ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hm
    omega
  refine ⟨m,⟨h₀⟩,n,hn.2,?_,hm.1,hm.2,dvd_mul_right _ _⟩
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [mul_left_comm]
  omega

omit [NeZero l] [NeZero m] [NeZero p] [NeZero d] in
theorem BlockSize.short (w : BlockSize p l d n m) : 2*(l*n) ≤ p := by
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ w.half).trans w.fit

def Front (V : ZMod p → ℂ) := ∀ z, V z ≠ 0 → 8*z.val < p

omit [NeZero l] [NeZero d] [NeZero m] [NeZero p] in
theorem Front.below (hv : Front V) (w : BlockSize p l d n m) {z : ZMod p} (hz : V z ≠ 0) :
    z.val < l*n := by
  have ht := hv _ hz
  have he := w.cover
  omega

omit [NeZero l] [NeZero d] [NeZero m] in
theorem Front.rebuild (hv : Front V) (w : BlockSize p l d n m) :
    padded p (l*n) (fun i : ℤ => V i) = V := by
  funext z
  rw [padded_val w.short,Int.cast_natCast,ZMod.natCast_zmod_val]
  split
  · rfl
  next h => exact (not_ne_iff.mp (mt (hv.below w) h)).symm

def subsample (m l : ℕ) [NeZero m] (V : ZMod p → ℂ) (t : ℝ) (x : ZMod m) :=
  V ((l*x.val:ℕ):ZMod p) * additive (t*log l)

omit [NeZero d] [NeZero l] [NeZero p] in
theorem BlockSize.val (w : BlockSize p l d n m) (hl : 0 < l) (x : ZMod m) :
    (((l*x.val:ℕ):ZMod p)).val = l*x.val :=
  ZMod.val_cast_of_lt ((Nat.mul_lt_mul_of_pos_left x.val_lt hl).trans_le w.fit)

omit [NeZero d] [NeZero p] in
theorem sub_small (w : BlockSize p l d n m) (hv : Front V) {x : ZMod m}
    (hx : V ((l*x.val:ℕ):ZMod p) ≠ 0) : x.val < n := by
  have he := hv.below w hx
  rw [w.val (NeZero.pos _) x] at he
  exact lt_of_mul_lt_mul_left he (Nat.zero_le _)

omit [NeZero d] [NeZero m] [NeZero l] in
theorem zero_origin (hv : Interior A K V) : V 0 = 0 := by
  by_contra hn
  have hp := NeZero.pos p
  have ha := zero_lt_one.trans_le hv.scale
  have he := hv.left 0 hn
  rw [ZMod.val_zero,Nat.cast_zero] at he
  exact (lt_irrefl _) ((show 0 < (p:ℝ)/A by positivity).trans_le he)

end Mellin

end
end
end Complements
