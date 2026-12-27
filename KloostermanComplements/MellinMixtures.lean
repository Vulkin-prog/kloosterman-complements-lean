module

public import KloostermanComplements.HighPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An abstract mass bound, point evaluation and support after a restriction -/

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

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

def pieces (p l R : ℕ) [NeZero p] (A K T : ℝ) (P : ℕ → ℝ → Prop) :
    Set (ZMod p → ℂ) :=
  {G | ∃ (d : ℕ) (_hd : NeZero d) (χ : DirichletCharacter ℂ d) (t : ℝ)
    (V : ZMod p → ℂ), l*d ≤ R ∧ χ.IsPrimitive ∧ Interior A K V ∧ Front V ∧
      |t| ≤ T ∧ P d t ∧ G = piece l χ V t}

def Family (R : ℕ) (A K Q T : ℝ) (P : ℕ → ℝ → Prop) (W : ℕ → ZMod p → ℂ) :=
  ∀ l ∈ Icc 1 R, Mixture (pieces p l R A K T P) Q (W l)

def total (R : ℕ) (W : ℕ → ZMod p → ℂ) (z : ZMod p) :=
  ∑ l ∈ Icc 1 R, W l z

def large (Z : ℝ) (d : ℕ) (t : ℝ) := Z ≤ d ∨ Z ≤ |t|

def small (Z : ℝ) (d : ℕ) (t : ℝ) := (d:ℝ) ≤ Z ∧ |t| ≤ Z

theorem point_bound {E : Set (ZMod p → ℂ)} (hf : Mixture E M F) (z : ZMod p)
    (hb : 0 ≤ B) (h : ∀ f ∈ E, ‖f z‖ ≤ B) : ‖F z‖ ≤ M*B := by
  let a (y : ZMod p) := if y = z then (p:ℂ) else 0
  have he (f : ZMod p → ℂ) : Peaks.test a f = f z := by
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [Peaks.test,Fintype.expect_eq_sum_div_card,ZMod.card]
    simp [a,mul_ite,hp]
  rw [← he F]
  exact hf a B hb fun f hv => by rw [he];exact h f hv

omit [NeZero l] in
theorem Family.unit (hw : Family R A K Q T P W)
    (hl : l ∈ Icc 1 R) (z : ZMod p) : ‖W l z‖ ≤ Q := by
  refine le_trans (point_bound (hw _ hl) z zero_le_one ?_) (mul_one Q).le
  rintro f ⟨d,hd,χ,t,V,_,_,hv,_,_,_,rfl⟩
  exact piece_unit hv.unit l χ t z

omit [NeZero l] in
theorem Family.support (hw : Family R A K Q T P W)
    (hl : l ∈ Icc 1 R) {z : ZMod p} (hz : W l z ≠ 0) :
    l ∣ z.val ∧ 0 < z.val ∧ 8*z.val < p := by
  by_contra hn
  have ht : ‖W l z‖ ≤ Q*0 := by
    refine point_bound (hw _ hl) z le_rfl ?_
    rintro f ⟨d,hd,χ,t,V,_,_,hv,hs,_,_,rfl⟩
    refine le_of_eq (norm_eq_zero.mpr ?_)
    by_contra h
    obtain ⟨hu,hu'⟩ := piece_ne h
    refine hn ⟨hu,Nat.pos_of_ne_zero ?_,hs _ hu'⟩
    intro he
    rw [(ZMod.val_eq_zero z).mp he,zero_origin hv] at hu'
    exact hu' rfl
  rw [mul_zero] at ht
  exact (norm_pos_iff.mpr hz).not_ge ht

theorem Family.front (hw : Family R A K Q T P W) : Front (total R W) := by
  intro z hz
  obtain ⟨l,hl,hh⟩ := exists_ne_zero_of_sum_ne_zero hz
  exact (hw.support hl hh).2.2

theorem Family.bound (hw : Family R A K Q T P W)
    (b : Budget p R A K Q T) (z : ZMod p) : ‖total R W z‖ ≤ Q^2 := by
  let s := (Icc 1 R).filter fun l => W l z ≠ 0
  have he : total R W z = ∑ l ∈ s, W l z := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    exact fun i hi hu => not_ne_iff.mp fun h => hu (mem_filter.mpr ⟨hi,h⟩)
  by_cases hz : 0 < z.val
  · have hs : s ⊆ z.val.divisors := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact Nat.mem_divisors.mpr ⟨(hw.support hi h).1,hz.ne'⟩
    have hq := zero_lt_one.trans_le b.norm
    have ht := (Nat.cast_le.mpr (card_le_card hs)).trans
      (b.divisors _ (mem_Icc.mpr ⟨hz,z.val_lt.le⟩))
    rw [he, sq]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => hw.unit
      (mem_filter.mp hi).1 z).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht hq.le
  have hv : total R W z = 0 := by
    refine sum_eq_zero fun i hi => ?_
    by_contra hv
    exact hz (hw.support hi hv).2.1
  rw [hv,norm_zero]
  exact sq_nonneg _

end Mellin

end
end
end Complements
