module

public import KloostermanComplements.PhaseSplit
public import BilinearSampling.ArcCost
public import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A real linear phase on an integer interval of arbitrary length -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open RML.ExpSum.Weil

variable {p : ℕ} [NeZero p] {S : ℝ}

theorem interval_sum {M : Type*} [AddCommMonoid M] (a b : ℤ)
    (F : ℤ → M) :
    ∑ i ∈ Icc a b, F i = ∑ n ∈ range (b+1-a).toNat, F (a+n) := by
  symm
  refine sum_bij (fun n _ => a+n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ j _ he
    omega
  · intro i hi
    rw [mem_Icc] at hi
    exact ⟨(i-a).toNat,mem_range.mpr (by omega),by omega⟩

theorem ladder (a b : ℤ) (F : ℤ → ℂ) (z : ℂ) (hf : ∀ i, ‖F i‖ = 1)
    (hz : ∀ i, F (i+1) = F i * z) :
    ‖∑ i ∈ Icc a b, F i‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul,interval_sum,sum_mul]
  have he (n : ℕ) : F (a+n)*(z-1) = F (a+↑(n+1)) - F (a+n) := by
    rw [mul_sub,mul_one,Nat.cast_add,Nat.cast_one,← add_assoc,hz]
  simp_rw [he]
  rw [sum_range_sub (fun n : ℕ => F (a+n))]
  exact (norm_sub_le _ _).trans (by rw [hf,hf];norm_num)

theorem additive_zero : additive 0 = 1 := by simp [additive]

theorem additive_approx (p : ℕ) [NeZero p] (t : ℝ) :
    ‖additive t - ZMod.stdAddChar ((round (t*p):ℤ):ZMod p)‖ ≤ (7/2)/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [additive_iff_char]
  refine (additive_lip _ _).trans ?_
  rw [le_div_iff₀ hp,mul_assoc,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
      sub_mul,div_mul_cancel₀ _ hp.ne']
  nlinarith [abs_sub_round (t*p), Real.pi_lt_d2, Real.pi_pos]

theorem chord_lower (t : ℝ) {j : ZMod p} (hj : j ≠ 0) :
    (zmodFrequencyDistance j:ℝ)/(2*p) ≤
      ‖additive t * ZMod.stdAddChar (j - (round (t*p):ZMod p)) - 1‖ := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  let k := (round (t*p):ZMod p)
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have he : ‖ψ j - additive t * ψ (j-k)‖ ≤ (7/2)/p := by
    rw [show ψ j = ψ k * ψ (j-k) by rw [← AddChar.map_add_eq_mul,add_sub_cancel],
      ← sub_mul,norm_mul,AddChar.norm_apply,mul_one,norm_sub_rev]
    exact additive_approx p t
  have hh : (1:ℝ) ≤ zmodFrequencyDistance j := by exact_mod_cast zmodFrequencyDistance_pos hj
  have h₁ := (stdAddChar_chord_lower hj).trans (norm_sub_le_norm_sub_add_norm_sub
    (ψ j) (additive t * ψ (j-k)) 1)
  have hu : (zmodFrequencyDistance j:ℝ)/(2*p)+(7/2)/p ≤ 4*zmodFrequencyDistance j/p := by
    field_simp
    linarith
  exact le_of_add_le_add_right ((hu.trans h₁).trans
    ((add_le_add_left he _).trans_eq (add_comm _ _)))

def weighted (t : ℝ) (j : ZMod p) (x : ℤ) :=
  additive (t*x) * ZMod.stdAddChar (j*(x:ZMod p))

def transform (S t : ℝ) (j : ZMod p) :=
  (p:ℂ)⁻¹ * ∑ x ∈ axis S, weighted t j x

theorem weighted_norm (t : ℝ) (j : ZMod p) (x : ℤ) :
    ‖weighted t j x‖ = 1 := by rw [weighted,norm_mul,additive_norm,AddChar.norm_apply,mul_one]

theorem weighted_step (t : ℝ) (j : ZMod p) (x : ℤ) :
    weighted t j (x+1) = weighted t j x * (additive t * ZMod.stdAddChar j) := by
  simp only [weighted,Int.cast_add,Int.cast_one,mul_add,mul_one,additive_add,
    AddChar.map_add_eq_mul]
  ring

theorem transform_trivial (hS : 1 ≤ S) (t : ℝ) (j : ZMod p) :
    ‖transform S t j‖ ≤ 3*S/p := by
  rw [transform,norm_mul,norm_inv,Complex.norm_natCast,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (bounded_sum _ _ 1 fun x _ => (weighted_norm _ _ _).le).trans (by rw [mul_one];exact axis_size hS)

theorem transform_shift (t : ℝ) {j : ZMod p} (hj : j ≠ 0) :
    ‖transform S t (j - (round (t*p):ZMod p))‖ ≤ 4*FreeNumerator.Cut.weight j := by
  let k := j - (round (t*p):ZMod p)
  have he := ladder (-⌊S⌋) ⌊S⌋ (weighted t k) _ (weighted_norm t k) (weighted_step t k)
  have h := (mul_le_mul_of_nonneg_left (chord_lower t hj)
    (norm_nonneg (∑ x ∈ axis S, weighted t k x))).trans he
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hj' : (0:ℝ) < zmodFrequencyDistance j := by exact_mod_cast zmodFrequencyDistance_pos hj
  change ‖transform S t k‖ ≤ _
  rw [transform,norm_mul,norm_inv,Complex.norm_natCast,FreeNumerator.Cut.weight,ite_eq_right hj]
  field_simp at h ⊢
  linarith

def fee (p : ℕ) (S : ℝ) := 3*S/p + 4*Sampling.Arc.fee p

theorem transform_mass (hS : 1 ≤ S) (p : ℕ) [NeZero p] (t : ℝ) :
    ∑ j : ZMod p, ‖transform S t j‖ ≤ fee p S := by
  let k := (round (t*p):ZMod p)
  have he : ∑ j : ZMod p, ‖transform S t j‖ =
      ∑ j : ZMod p, ‖transform S t (j-k)‖ :=
    (Fintype.sum_equiv (Equiv.subRight k) _ _ (fun j => rfl)).symm
  rw [he]
  have hb (j : ZMod p) : ‖transform S t (j-k)‖ ≤
      (if j = 0 then 3*S/p else 0) + 4*FreeNumerator.Cut.weight j := by
    by_cases hj : j = 0
    · rw [ite_eq_left hj]
      exact (transform_trivial hS _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (FreeNumerator.Cut.weight_pos _).le))
    rw [ite_eq_right hj,zero_add]
    exact transform_shift t hj
  refine (sum_le_sum (fun j _ => hb j)).trans ?_
  rw [sum_add_distrib,← mul_sum,fee]
  simp only [sum_ite_eq', mem_univ,ite_true]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (FreeNumerator.Cut.weight_sum p) (by norm_num))

end Columns

end Plane

end
end
end Complements
