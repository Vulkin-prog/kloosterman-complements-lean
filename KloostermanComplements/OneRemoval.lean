module

public import KloostermanComplements.BoxEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing a factor averaged along one sampled direction -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem mean_unit {V : ι → ℂ} (h : UnitBound V) : ‖𝔼 i, V i‖ ≤ 1 :=
  (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun i _ => h i)).trans_eq (Fintype.expect_const _))

theorem mean_sq (V : ι → ℂ) : ‖𝔼 i, V i‖^2 ≤ 𝔼 i, ‖V i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans
    (expect_square_le _)

theorem real_mean_sq (V : ι → ℂ) : (𝔼 i, (V i).re)^2 ≤ 𝔼 i, ‖V i‖^2 := by
  rw [← expect_re]
  exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans (mean_sq _)

theorem remove (V G : ι → ℂ) (h : UnitBound G) :
    ‖𝔼 i, V i * G i‖^2 ≤ 𝔼 i, ‖V i‖^2 := by
  have he := norm_expect_mul_star_sq_le V (fun i => star (G i))
  simp only [star_star,norm_star] at he
  have ht : (𝔼 i, ‖G i‖^2) ≤ 1 := (expect_le_expect fun i _ =>
    pow_le_one₀ (norm_nonneg _) (h i)).trans_eq (Fintype.expect_const _)
  exact he.trans ((mul_le_mul_of_nonneg_left ht (expect_nonneg fun _ _ => sq_nonneg _)).trans_eq
    (mul_one _))

variable {K : Type*} [AddCommGroup K] [Fintype K]

def single (A : ι → K) (F G : K → ℂ) :=
  𝔼 s, 𝔼 z, F z * G (z+step A s)

omit [Nonempty ι] in
theorem single_reindex (A : ι → K) (F G : K → ℂ) :
    single A F G = 𝔼 z, (𝔼 i, F (z+A i)) * (𝔼 j, G (z+A j)) := by
  unfold single
  rw [pairs]
  simp_rw [Fintype.expect_mul_expect]
  rw [expect_comm (f := fun z i => 𝔼 j, F (z+A i) * G (z+A j))]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm (f := fun z j => F (z+A i) * G (z+A j))]
  refine expect_congr rfl fun j _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (A i)) _ _ ?_
  intro z
  simp only [Equiv.coe_addRight,step]
  rw [show z+A i+(A j-A i) = z+A j by abel]

theorem single_cs (A : ι → K) (F G : K → ℂ) (hg : UnitBound G) :
    ‖single A F G‖^2 ≤ oneBox A F := by
  rw [single_reindex,one_square]
  exact remove _ _ fun _ => mean_unit fun _ => hg _

theorem one_le (A : ι → K) {V : K → ℂ} (hv : UnitBound V) : oneBox A V ≤ 1 := by
  rw [one_square]
  refine (expect_le_expect fun z _ => ?_).trans_eq (Fintype.expect_const _)
  exact pow_le_one₀ (norm_nonneg _) (mean_unit (fun _ => hv _))

variable {κ τ σ : Type*} [Fintype κ] [Nonempty κ] [Fintype τ] [Nonempty τ]
    [Fintype σ] [Nonempty σ]

theorem two_le (X : ι → K) (Y : κ → K) {V : K → ℂ} (hv : UnitBound V) : two X Y V ≤ 1 :=
  (expect_le_expect (fun _ _ => one_le _ (hv.diff _))).trans_eq (Fintype.expect_const _)

theorem three_le (X : ι → K) (Y : κ → K) (Z : τ → K) {V : K → ℂ} (hv : UnitBound V) :
    three X Y Z V ≤ 1 :=
  (expect_le_expect (fun _ _ => two_le _ _ (hv.diff _))).trans_eq (Fintype.expect_const _)

theorem four_le (X : ι → K) (Y : κ → K) (Z : τ → K) (W : σ → K)
    {V : K → ℂ} (hv : UnitBound V) : four X Y Z W V ≤ 1 :=
  (expect_le_expect (fun _ _ => three_le _ _ _ (hv.diff _))).trans_eq (Fintype.expect_const _)

end Shifts

end
end
end Complements
