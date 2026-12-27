module

public import KloostermanComplements.TwoRemovals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dual presentation of the two-entry box and its mixed correlations -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ τ I : Type*} [AddCommGroup K] [Fintype K]
  [Fintype ι] [Fintype κ] [Fintype τ] [Fintype I]

def dual (X : ι → K) (h : K) (V : K → ℂ) (z : K) :=
  star (V (z+h)) * (𝔼 s, star (diff V h (z+step X s)))

theorem one_dual (X : ι → K) (h : K) (V : K → ℂ) :
    oneBox X (diff V h) = (𝔼 z, V z * dual X h V z).re := by
  unfold oneBox dual
  simp_rw [mul_expect]
  rw [← expect_re,expect_comm]
  simp only [diff,multiplicativeDerivative,mul_assoc]

theorem two_dual (X : I → ι → K) (A : I → κ → K) (V : K → ℂ) :
    (𝔼 n, two (X n) (A n) V) =
      (𝔼 z, V z * (𝔼 e : I × κ × κ, dual (X e.1) (step (A e.1) e.2) V z)).re := by
  unfold two
  simp_rw [one_dual,← expect_re]
  simp_rw [mul_expect]
  rw [expect_comm (f := fun z (e : I × κ × κ) =>
    V z * dual (X e.1) (step (A e.1) e.2) V z),pairs]

def mixed (X : ι → K) (Y : τ → K) (V : K → ℂ) (h k : K) :=
  𝔼 z, dual X h V z * star (dual Y k V z)

theorem mixed_joint (X : ι → K) (Y : τ → K) (V : K → ℂ) (h k : K) :
    mixed X Y V h k = joint X Y (move (diff V (h-k)) k)
      (fun z => star (diff V h z)) (diff V k) := by
  rw [joint_unfold]
  refine expect_congr rfl fun z _ => ?_
  unfold dual move
  rw [star_mul,← expect_star]
  simp only [star_star,show diff V (h-k) (z+k) = V (z+k)*star (V (z+h)) by
    simp only [diff,multiplicativeDerivative,show z+k+(h-k) = z+h by abel]]
  ring

theorem mixed_four [Nonempty ι] [Nonempty τ] (X : ι → K) (Y : τ → K) {V : K → ℂ}
    (hv : UnitBound V) (h k : K) : ‖mixed X Y V h k‖^4 ≤ two X Y (diff V (h-k)) := by
  rw [mixed_joint,← two_move X Y _ k]
  exact joint_four _ _ _ _ _ (fun z => by rw [norm_star];exact hv.diff h z) (hv.diff k)

end Shifts

end
end
end Complements
