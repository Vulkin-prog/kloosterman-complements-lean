module

public import KloostermanComplements.BoxEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Switching between the two derivative conventions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ τ I : Type*} [AddCommGroup K]

def deltaPlus (V : K → ℂ) (h : K) (z : K) := V (z+h)*star (V z)

theorem pos_star (V : K → ℂ) (h : K) : deltaPlus V h = star (diff V h) := by
  funext z
  simp only [deltaPlus,Pi.star_apply,diff,multiplicativeDerivative,star_mul,star_star]

theorem diff_star (V : K → ℂ) (h : K) : diff (star V) h = star (diff V h) := by
  funext z
  simp only [Pi.star_apply,diff,multiplicativeDerivative,star_mul,star_star]
  ring

variable [Fintype K] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype I]

theorem one_star (X : ι → K) (V : K → ℂ) : oneBox X (star V) = oneBox X V := by
  unfold oneBox
  simp_rw [diff_star,Pi.star_apply,expect_star]
  rfl

theorem two_star (X : ι → K) (Y : κ → K) (V : K → ℂ) : two X Y (star V) = two X Y V := by
  unfold two
  simp_rw [diff_star,one_star]

theorem three_star (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) :
    three X Y Z (star V) = three X Y Z V := by
  unfold three
  simp_rw [diff_star,two_star]

end Shifts

end
end
end Complements
