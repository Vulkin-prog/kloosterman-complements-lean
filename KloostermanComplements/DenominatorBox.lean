module

public import KloostermanComplements.SlideBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the mask bounds in all three denominators -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {E F : ℝ}

abbrev Den := ℤ × ℤ × ℤ

def denBox (D E F : ℝ) :=
  denominators D ×ˢ denominators E ×ˢ denominators F

theorem mem_box {d : Den} : d ∈ denBox D E F ↔
    d.1 ∈ denominators D ∧ d.2.1 ∈ denominators E ∧ d.2.2 ∈ denominators F := by
  simp only [denBox,mem_product]

theorem den_sum {H : Type*} [AddCommMonoid H] (D E F : ℝ) (G : Den → H) :
    ∑ d ∈ denBox D E F, G d = ∑ q ∈ denominators D, ∑ k ∈ denominators E,
      ∑ l ∈ denominators F, G (q,k,l) := by
  simp only [denBox,sum_product]

omit [NeZero p] in
theorem majorant_expand (r s t D E F : ℝ) (X Y Z : ZMod p) (L : ℝ) :
    majorant r D X * (majorant s E Y * (majorant t F Z * L)) =
      216 * ∑ d ∈ denBox D E F, factor r d.1 X * (factor s d.2.1 Y * (factor t d.2.2 Z*L)) := by
  rw [den_sum]
  simp only [majorant,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold factor
  ring

omit [NeZero h] in
theorem accepted_bound (hr : Width p r) (hs : Width p s) (ht : Width p t)
    (D E F : ℝ) (V : Cylinder h p → ℂ) (m n : Tet (ZMod h))
    (u v w : ZMod p) (A B : Tet (ZMod p)) :
    accepted V m n r s t D E F u v w A B ≤
      216 * ∑ d ∈ denBox D E F, if (A,B) ∈ links V m n r s t d.1 d.2.1 d.2.2 then
        ‖amp V m A‖ * ‖amp V n B‖ else 0 := by
  unfold accepted
  split
  next he =>
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (paired_bound ..) (majorant_nn ..)) (majorant_nn ..))
      (majorant_nn ..)).trans ?_
    rw [majorant_expand]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun d _ => fixed_term hr hs ht he V m n _ _ _) (by norm_num)
  next =>
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split <;> positivity)

omit [NeZero h] in
theorem joined_eq (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (r s t : ℝ) (d : Den) :
    joined V m n r s t d.1 d.2.1 d.2.2 =
      ∑ z : Tet (ZMod p) × Tet (ZMod p), if z ∈ links V m n r s t d.1 d.2.1 d.2.2 then
        ‖amp V m z.1‖ * ‖amp V n z.2‖ else 0 := by
  rw [← sum_filter,show (univ.filter fun z => z ∈ links V m n r s t d.1 d.2.1 d.2.2) =
    links V m n r s t d.1 d.2.1 d.2.2 by ext;simp]
  rfl

theorem fixed_bound (hr : Width p r) (hs : Width p s) (ht : Width p t)
    (D E F : ℝ) (V : Cylinder h p → ℂ)
    (a i j k : ZMod h) (u v w : ZMod p) :
    fixed r s t D E F V a i j k u v w ≤
      216 * ∑ d ∈ denBox D E F,
        joined V (front a i j k) (back a i j k) r s t d.1 d.2.1 d.2.2 := by
  rw [fixed_formula,← Fintype.sum_prod_type' (accepted V (front a i j k)
    (back a i j k) r s t D E F u v w)]
  simp_rw [joined_eq]
  rw [sum_comm (s := denBox D E F),mul_sum]
  exact sum_le_sum (fun z _ => accepted_bound hr hs ht D E F V _ _ u v w z.1 z.2)

end Spectrum

end
end
end Complements
