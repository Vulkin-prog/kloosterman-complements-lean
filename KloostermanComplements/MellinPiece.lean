module

public import KloostermanComplements.ShortBlockJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One formula for both the additive envelope and the large-parameter estimate -/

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

def piece (l : ℕ) (χ : DirichletCharacter ℂ d) (V : ZMod p → ℂ) (t : ℝ) (z : ZMod p) :=
  if l ∣ z.val then twist t V z * χ ((z.val/l:ℕ):ZMod d) else 0

omit [NeZero l] [NeZero p] [NeZero d] in
theorem piece_ne {z : ZMod p} (h : piece l χ V t z ≠ 0) : l ∣ z.val ∧ V z ≠ 0 := by
  unfold piece at h
  split at h
  next he => exact ⟨he,left_ne_zero_of_mul (left_ne_zero_of_mul h)⟩
  exact False.elim (h rfl)

omit [NeZero p] in
theorem piece_masked (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ d)
    (V : ZMod p → ℂ) (t : ℝ) :
    piece l χ V t = masked (twist t V) (periodic l (fun x => χ x)) := by
  have he (n : ℕ) :
      periodic l (fun x => χ x) (n:ZMod (l*d)) =
        if l ∣ n then χ ((n/l:ℕ):ZMod d) else 0 := by
    by_cases h : l ∣ n
    · obtain ⟨i,rfl⟩ := h
      have hh : ((l*i:ℕ):ZMod (l*d)) = stretchIndex l (i:ZMod d) := by
        have ht := inclusion_cast (l := l) (m := d) (i:ℤ)
        simp only [Int.cast_mul,Int.cast_natCast] at ht
        rw [← Nat.cast_mul] at ht
        rw [← ht,← ZMod.natCast_zmod_val (inclusion l d (i:ZMod d)),inclusion_val]
        rfl
      rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (NeZero.pos _),
        hh,periodic_at]
    rw [ite_eq_right h,periodic,ite_eq_right]
    intro hj
    have hu := reduce_nat (dvd_mul_right l d) ((n:ZMod (l*d)).val)
    rw [ZMod.natCast_zmod_val,reduce_nat] at hu
    exact h ((ZMod.natCast_eq_zero_iff n l).mp
      (hu.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hj)))
  funext z
  rw [piece,masked,he]
  split <;> simp

omit [NeZero l] [NeZero p] [NeZero d] in
theorem piece_front (hs : Front V) (l : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) :
    Front (piece l χ V t) := fun z hz => hs z (piece_ne hz).2

omit [NeZero l] [NeZero p] [NeZero d] in
theorem piece_unit (hv : UnitBound V) (l : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) :
    UnitBound (piece l χ V t) := by
  intro z
  rw [piece]
  split
  · rw [norm_mul,norm_twist]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv z)).trans (χ.norm_le_one _)
  simp

theorem piece_low (hv : Interior A K V) (hχ : χ.IsPrimitive) (hr : l*d ≤ R)
    (hd : (d:ℝ) ≤ Z) (ht : |t| ≤ Z) :
    piece l χ V t ∈ atoms p l R Z (K+7*Z*A) := by
  have ha := zero_lt_one.trans_le hv.scale
  rw [piece_masked]
  refine atom_primitive ⟨twist_unit hv.unit t,(twist_short hv t).support,
    (twist_jump hv t).trans ?_⟩ hχ hd hr
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 7)) ha.le)

omit [NeZero m] [NeZero l] [NeZero p] [NeZero d] in
theorem piece_block (w : BlockSize p l d n m)
    {i : ℤ} (hi : i ∈ block 0 (l*n)) (h : ¬ (l:ℤ) ∣ i) :
    piece l χ V t (i:ZMod p) = 0 := by
  rw [mem_block] at hi
  have hp := w.short
  by_contra hn
  have he := (piece_ne hn).1
  have hs : (i:ZMod p) = (i.toNat:ZMod p) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hi.1]
  rw [hs,ZMod.val_cast_of_lt (by omega)] at he
  apply h
  rw [← Int.toNat_of_nonneg hi.1]
  exact_mod_cast he

end Mellin

end
end
end Complements
