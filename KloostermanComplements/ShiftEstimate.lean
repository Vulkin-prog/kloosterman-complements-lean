module

public import KloostermanComplements.DirectionTail
public import KloostermanComplements.FourthCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three-shift bound for arbitrary integer directions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane
variable {K ι : Type*} [AddCommGroup K] [Fintype K] [Fintype ι] [Nonempty ι]
  {R T : ℕ} [NeZero R] [NeZero T] {U H : ℝ} (X : Fin R → ι → K) (B L : ℤ →+ K)
  {V : K → ℂ}

def horizontalMean (V : K → ℂ) (U : ℝ) :=
  𝔼 y ∈ Plane.axis U, independent X (diff V (L y))

omit [NeZero R] [Nonempty ι] in
theorem horizontal_nn (V : K → ℂ) (U : ℝ) : 0 ≤ horizontalMean X L V U :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => three_nn _ _ _ _

theorem shift_parameter (hrt : R ≤ T) (hU : 2*R*T ≤ U) (hp : 0 < H) (hv : UnitBound V) :
    shared X (shear T B L) V ^64 ≤ 1/(R:ℝ)^2 + 54*H/R +
      108*U/(T*H)*horizontalMean X L V U := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have ht : (R:ℝ) ≤ T := by exact_mod_cast hrt
  have h1 : 1 ≤ U := (one_le_mul_of_one_le_of_one_le (by linarith : (1:ℝ) ≤ 2*R)
    (hr.trans ht)).trans hU
  let G (k i j : Fin R) := 108*U/(T*H) *
    𝔼 y ∈ Plane.axis U, three (X i) (X j) (X k) (diff V (L y))
  let F (k i j : Fin R) := four (X i) (X j) (X k) (fourthEntry (shear T B L) i j k) V
  have he (k : Fin R) : (𝔼 i, 𝔼 j, F k i j) ≤ 1/(R:ℝ)^2 + 54*H/R + 𝔼 i, 𝔼 j, G k i j := by
    refine tail_mean k hp.le _ _ (fun _ _ => four_le _ _ _ _ hv)
      (fun _ _ => mul_nonneg (by positivity) (expect_nonneg fun _ _ => three_nn _ _ _ _)) ?_
    intro i j ha hu
    exact indexed_four B L _ _ _ _ ha hp
      (hu.trans ((red_le ha).trans ((direction_le _ _ _).trans ht))) hu hU h1
  refine ((separate_twice X (shear T B L) hv).trans (expect_le_expect fun k _ => he k)).trans_eq ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine congrArg (fun r : ℝ => 1/(R:ℝ)^2+54*H/R+r) ?_
  unfold G horizontalMean independent
  simp_rw [← mul_expect]
  refine congrArg (fun r : ℝ => 108*U/(T*H)*r) ?_
  symm
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem optimize {a b R T U E : ℝ} (hr : 0 < R) (ht : 0 < T)
    (he : ∀ H : ℝ, 0 < H → a ≤ b + 54*H/R + 108*U/(T*H)*E) :
    a ≤ b + √(23328*U/(T*R)*E) := by
  by_cases hab : a ≤ b
  · exact hab.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have hp := sub_pos.mpr (lt_of_not_ge hab)
  have hu := he ((a-b)*R/108) (by positivity)
  rw [← sub_le_iff_le_add']
  apply le_sqrt_of_sq_le
  field_simp at hu ⊢
  linarith

theorem three_shift (hrt : R ≤ T) (hU : 2*R*T ≤ U) (hv : UnitBound V) :
    shared X (shear T B L) V ^64 ≤ 1/(R:ℝ)^2 +
      √(23328*U/(T*R)*horizontalMean X L V U) :=
  optimize (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)) fun _ hp => shift_parameter X B L hrt hU hp hv

end Shifts

end
end
end Complements
