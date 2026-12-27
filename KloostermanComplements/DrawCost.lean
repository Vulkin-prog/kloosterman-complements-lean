module

public import KloostermanComplements.Draws
public import KloostermanComplements.HorizontalBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of a fixed horizontal displacement -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane
variable {K : Type*} [AddCommGroup K] {T R : ℕ} {i j k : Fin R}

open Amplification
variable {a : Point} {H U : ℝ} {d : Draw T} {s : Finset (Draw T)}

theorem draw_count (ha : a ≠ 0) (hp : 0 < H) (ht : H ≤ T) (hu : H ≤ size (redPair a))
    {y : ℤ} (h : ∀ i ∈ s, label i = label d ∧ horizontal a d i = y) :
    (s.card:ℝ) ≤ T * (6*(T/H)) := by
  have hw : Ways s (fun i => i.1.2) T :=
    ways _ (t := univ) (by rw [card_univ,Fintype.card_fin]) (fun _ _ => mem_univ _)
  refine price h hw (by positivity) ?_
  intro b _ r hr
  refine slope_fiber ha hp ht hu coord (fun i _ => coord_le i) ?_ ?_
  · intro i hi j hj
    exact sub_left_inj.mp ((hr i hi).1.2.trans (hr j hj).1.2.symm)
  · intro i hi j hj hq
    exact draw_inj hq ((hr i hi).1.1.trans (hr j hj).1.1.symm)
      ((hr i hi).2.trans (hr j hj).2.symm)

theorem weighted_fiber {ι J : Type*} [DecidableEq J] {s : Finset ι} {t : Finset J}
    {C : ℝ} {f : ι → J} (h : ∀ i ∈ s, f i ∈ t) (G : J → ℝ)
    (hg : ∀ y, 0 ≤ G y) (hu : ∀ y ∈ t, ((s.filter fun i => f i = y).card:ℝ) ≤ C) :
    ∑ i ∈ s, G (f i) ≤ C*∑ y ∈ t, G y := by
  rw [← sum_fiberwise_of_maps_to' h,mul_sum]
  exact sum_le_sum fun y hy => by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hu y hy) (hg _)

theorem draw_sum (ha : a ≠ 0) (hp : 0 < H) (ht : H ≤ T) (hu : H ≤ size (redPair a))
    (hr : size a ≤ R) (hU : 2*R*T ≤ U) (h1 : 1 ≤ U)
    (G : ℤ → ℝ) (hg : ∀ y, 0 ≤ G y) (d : Draw T) :
    ∑ e ∈ same label d, G (horizontal a d e) ≤
      T * (6*(T/H)) * (3*U) * 𝔼 y ∈ Plane.axis U, G y := by
  have hh (e : Draw T) (_ : e ∈ same label d) :
      horizontal a d e ∈ Plane.axis U := Plane.mem_axis.mpr ((horizontal_le hr d e).trans hU)
  refine (weighted_fiber hh G hg (C := T * (6*(T/H))) ?_).trans ?_
  · intro y _
    exact draw_count ha hp ht hu (d := d) (y := y) fun i hi =>
      ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩
  rw [← card_mul_expect,mul_assoc ((T:ℝ)*(6*(T/H))) (3*U)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Plane.axis_size h1) (expect_nonneg fun y _ => hg y))
    (by positivity)

theorem draw_size : (Fintype.card (Draw T):ℝ) = (T:ℝ)^4 := by
  simp only [Draw,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

end Shifts

end
end
end Complements
