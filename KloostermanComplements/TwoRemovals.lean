module

public import KloostermanComplements.OneRemoval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two missing factors and a rectangle -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ τ σ I : Type*} [AddCommGroup K] [Fintype K]
  [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
  [Fintype τ] [Nonempty τ] [Fintype σ] [Nonempty σ] [Fintype I] [Nonempty I]

def joint (X : ι → K) (Y : κ → K) (F G H : K → ℂ) :=
  𝔼 t, single X (fun z => F z * H (z+step Y t)) G

omit [Nonempty ι] [Nonempty κ] in
theorem folded (X : ι → K) (Y : κ → K) (F H : K → ℂ) :
    (𝔼 t, oneBox X (fun z => F z * H (z+step Y t))) =
    𝔼 s, (single Y (diff F (step X s)) (diff H (step X s))).re := by
  unfold oneBox single
  rw [expect_comm]
  refine expect_congr rfl fun s _ => ?_
  rw [expect_re]
  refine expect_congr rfl fun t _ => congrArg Complex.re ?_
  refine expect_congr rfl fun z _ => ?_
  simp only [diff,multiplicativeDerivative,star_mul,add_right_comm z (step X s) (step Y t)]
  ring

theorem joint_four (X : ι → K) (Y : κ → K) (F G H : K → ℂ)
    (hg : UnitBound G) (hh : UnitBound H) : ‖joint X Y F G H‖^4 ≤ two X Y F := by
  have he : ‖joint X Y F G H‖^2 ≤ 𝔼 t, oneBox X (fun z => F z * H (z+step Y t)) :=
    (mean_sq _).trans (expect_le_expect fun t _ => single_cs X _ G hg)
  rw [folded] at he
  rw [show 4 = 2*2 by decide,pow_mul,two_comm]
  exact (pow_le_pow_left₀ (sq_nonneg _) he 2).trans
    ((real_mean_sq _).trans (expect_le_expect fun s _ => single_cs _ _ _ (hh.diff _)))

omit [Nonempty ι] [Nonempty κ] in
theorem joint_unfold (X : ι → K) (Y : κ → K) (F G H : K → ℂ) :
    joint X Y F G H =
      𝔼 z, F z * (𝔼 s, G (z+step X s)) * (𝔼 t, H (z+step Y t)) := by
  unfold joint single
  simp_rw [mul_expect,expect_mul]
  rw [expect_comm (f := fun z t => 𝔼 s, F z*G (z+step X s)*H (z+step Y t))]
  refine expect_congr rfl fun t _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun z _ => expect_congr rfl fun s _ => by ring

end Shifts

end
end
end Complements
