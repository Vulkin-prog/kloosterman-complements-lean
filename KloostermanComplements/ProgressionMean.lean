module

public import KloostermanComplements.CyclicLift
public import KloostermanComplements.LinearReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation along integer segments -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {R : ℕ}

def progression (R : ℕ) (u : ℝ) := 𝔼 i : Fin R, additive (index i*u)

theorem progression_le [NeZero R] (u : ℝ) : ‖progression R u‖ ≤ 1 :=
  mean_unit fun _ => (Plane.additive_norm _).le

theorem ladder_bound (a b : ℤ) (u : ℝ) :
    ‖∑ i ∈ Icc a b, additive (i*u)‖ * (2*distZ u) ≤ 1 := by
  have he := Plane.Columns.ladder a b (fun i => additive (i*u)) (additive u)
    (fun _ => Plane.additive_norm _) fun i => by
      rw [Int.cast_add,Int.cast_one,add_mul,one_mul,Plane.additive_add]
  have hc : 4*distZ u ≤ ‖additive u - 1‖ := FreeNumerator.chord u
  linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (∑ i ∈ Icc a b, additive (i*u)))]

theorem index_interval {A : Type*} [AddCommMonoid A] (T : ℕ) (F : ℤ → A) :
    (∑ i : Fin T, F (index i)) = ∑ n ∈ Icc (1:ℤ) T, F n := by
  rw [Plane.Columns.interval_sum,show (↑T+1-1:ℤ).toNat = T by omega,
    ← Fin.sum_univ_eq_sum_range (fun n => F (1+n))]
  exact sum_congr rfl fun i _ => by rw [index,add_comm]

theorem progression_bound [NeZero R] (u : ℝ) :
    ‖progression R u‖ * (2*distZ u) ≤ 1/(R:ℝ) := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos R
  rw [progression,Fintype.expect_eq_sum_div_card,Fintype.card_fin,norm_div,
    Complex.norm_natCast,div_mul_eq_mul_div,index_interval R (fun i => additive (i*u))]
  exact div_le_div_of_nonneg_right (ladder_bound _ _ _) hr.le

theorem progression_minor [NeZero R] {u D : ℝ} (hd : 0 < D)
    (hn : ¬ Near u (D/R)) : ‖progression R u‖ ≤ 1/(2*D) := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos R
  have hh := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (lt_of_not_ge (mt near_iff.mpr hn)).le
    (show (0:ℝ) ≤ 2 by norm_num)) (norm_nonneg (progression R u))).trans
    (progression_bound u)
  field_simp at hh ⊢
  linarith

end Spectrum

end
end
end Complements
