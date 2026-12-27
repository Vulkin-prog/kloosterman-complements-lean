module

public import KloostermanComplements.PositiveGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An error of one nonzero mode for a positive grid weight -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Grid

variable {T : ℕ} [NeZero T]

variable {α : Type*} {s : Finset α} {x : α → ℝ} {F : α → ℂ} {B : ℝ}

/-- The bound is needed only for nonzero frequencies of absolute value below T. -/
def Modes (s : Finset α) (x : α → ℝ) (F : α → ℂ) (T : ℕ) (B : ℝ) :=
  ∀ k : ℤ, k ≠ 0 → |(k:ℝ)| < T → ‖∑ v ∈ s, F v * additive (k*x v)‖ ≤ B

def part (t i j : ZMod T) (y : ℝ) :=
  additive ((index i j:ℝ)*gap t y) - if i = j then 1 else 0

theorem expand (t : ZMod T) (y : ℝ) :
    (kernel t y:ℂ) * (T:ℂ)^2 - (T:ℂ) = ∑ i, ∑ j, part t i j y := by
  rw [mul_comm,packet_sq]
  simp [part,sum_sub_distrib,ZMod.card]

theorem Modes.bound (h : Modes s x F T B) (hb : 0 ≤ B) (t i j : ZMod T) :
    ‖∑ v ∈ s, F v * part t i j (x v)‖ ≤ B := by
  by_cases he : i = j
  · simpa [he,part,index,additive_zero] using hb
  have hh (v : α) : F v * part t i j (x v) =
      F v * additive ((index i j:ℝ) * x v) * additive (-((index i j:ℝ)*node t)) := by
    rw [part,ite_eq_right he,sub_zero,gap,mul_sub,sub_eq_add_neg,additive_add,mul_assoc]
  simp_rw [hh]
  rw [← sum_mul,norm_mul,additive_norm,mul_one]
  exact h _ (index_ne he) (index_bound _ _)

theorem Modes.error (h : Modes s x F T B) (hb : 0 ≤ B) (t : ZMod T) :
    ‖(∑ v ∈ s, F v * (kernel t (x v):ℂ)) - (∑ v ∈ s, F v)/(T:ℂ)‖ ≤ B := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have hn : (T:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have he : ((∑ v ∈ s, F v * (kernel t (x v):ℂ)) - (∑ v ∈ s, F v)/(T:ℂ)) * (T:ℂ)^2 =
      ∑ i, ∑ j, ∑ v ∈ s, F v * part t i j (x v) := by
    rw [sub_mul,show (∑ v ∈ s, F v)/(T:ℂ)*(T:ℂ)^2 = (∑ v ∈ s, F v)*(T:ℂ) by field_simp,
      sum_mul,sum_mul,← sum_sub_distrib]
    simp_rw [mul_assoc,← mul_sub,expand,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  rw [← Complex.norm_natCast,← norm_pow,← norm_mul,he]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum (fun j _ => h.bound hb t i j)))) ?_
  simp [ZMod.card]
  exact le_of_eq (by ring)

theorem Modes.weighted (h : Modes s x F T B) (hb : 0 ≤ B) (t : ZMod T) {C : ℝ}
    (hc : ‖∑ v ∈ s, F v‖ ≤ C) :
    ‖∑ v ∈ s, F v * (kernel t (x v):ℂ)‖ ≤ C/T + B := by
  refine (norm_le_norm_sub_add _ ((∑ v ∈ s, F v)/(T:ℂ))).trans ?_
  rw [norm_div,Complex.norm_natCast,add_comm]
  exact add_le_add (div_le_div_of_nonneg_right hc (by positivity)) (h.error hb t)

theorem Modes.count (h : Modes s x (fun _ => 1) T B) (hb : 0 ≤ B) (t : ZMod T) :
    ∑ v ∈ s, kernel t (x v) ≤ (s.card:ℝ)/T + B := by
  have hh := h.weighted hb t (C := s.card) (by simp)
  simp only [one_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

end Grid

end Columns

end Plane

end
end
end Complements
