module

public import KloostermanComplements.FaceLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the unrestricted row by Parseval -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}

def liftTet (h : ℕ) (a b x y : ℤ) := tet (a:ZMod h) (b:ZMod h) (x:ZMod h) (y:ZMod h)

omit [NeZero h] in
theorem test_mass (hu : UnitBound V) {F : ZMod p → ZMod p → ZMod p → ℝ}
    (hf : ∀ α ξ ζ, 0 ≤ F α ξ ζ) :
    ∑ A, ‖amp V (liftTet h a b x y) A‖^2 * F A.1.1 A.2.1 A.2.2 ≤
      ∑ α, wt V a α * ∑ ξ, wt V x ξ * ∑ ζ, wt V y ζ * F α ξ ζ := by
  rw [tet_sum]
  refine sum_le_sum fun α _ => ?_
  have hi := mul_nonneg (wt_nn V a α) (sum_nonneg (s := univ) fun ξ _ =>
    mul_nonneg (wt_nn V x ξ) (sum_nonneg (s := univ) fun ζ _ => mul_nonneg (wt_nn V y ζ) (hf α ξ ζ)))
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hi (show ∑ β, wt V b β ≤ 1 from row_mass hu b))
  rw [sum_mul]
  simp only [liftTet,tet,amp_sq,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [NeZero h] in
theorem arc_mass (hu : UnitBound V) :
    ∑ A, ‖amp V (liftTet h a b x y) A‖^2 * flag (regularArc M N S Q A.2.2) ≤
      single M N S Q V y := by
  refine (test_mass hu (F := fun _ _ ζ => flag (regularArc M N S Q ζ))
    (fun _ _ _ => (flag_le _).1)).trans ?_
  have hi := single_nn (M := M) (N := N) (S := S) (Q := Q) (V := V) (y := y)
  have he (i : ℤ) : (∑ ξ, wt V i ξ * single M N S Q V y) ≤ single M N S Q V y := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left hi (row_mass hu i)
  exact (sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left (he x) (wt_nn V a α))).trans (he a)

theorem volume_test (hd : Detection h M N S Z Q r q) (hl : Localized M N S V)
    (hu : UnitBound V) (ha : a ∈ dyad M) (hx : x ∈ dyad M) (hy : y ∈ dyad M) :
    volume V (liftTet h a b x y) (reflected (liftTet h a b x y)) r s t q k l ≤
      triple M Z q V a x y + single M N S Q V y := by
  refine le_trans ?_ (add_le_add (test_mass (b := b) hu (F := miss M Z q a x y)
    (fun _ _ _ => trial_unit.1)) (arc_mass (a := a) (b := b) (x := x) hu))
  rw [← sum_add_distrib]
  simp_rw [← mul_add]
  unfold volume
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((links V (liftTet h a b x y)
    (reflected (liftTet h a b x y)) r s t q k l).image Prod.fst)) ?_)
  · refine sum_le_sum fun A hA => ?_
    obtain ⟨⟨A,B⟩,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨ha',hb,hc⟩ := mem_links.mp hB
    have hg := detect hd hl ha' hb hc
    simp only [liftTet,tet,height_eq ha hd.mp hd.hh,height_eq hx hd.mp hd.hh,
      height_eq hy hd.mp hd.hh] at hg
    exact le_mul_of_one_le_right (sq_nonneg _) hg
  exact fun _ _ _ => mul_nonneg (sq_nonneg _) (add_nonneg trial_unit.1 (flag_le _).1)

end Spectrum

end
end
end Complements
