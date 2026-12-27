module

public import KloostermanComplements.RectangleCS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent samples, box averages and their final square -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ τ σ I : Type*}

theorem pairs [Fintype ι] [Fintype κ] {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (f : ι × κ → E) : (𝔼 s, f s) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← univ_product_univ,expect_product]

def UnitBound (V : K → ℂ) := ∀ z, ‖V z‖ ≤ 1

variable [AddCommGroup K]

def step (A : ι → K) (s : ι × ι) := A s.2 - A s.1

def minus (A : ι → K) (B : κ → K) (s : ι × κ) := A s.1 - B s.2

abbrev diff (V : K → ℂ) (h : K) := multiplicativeDerivative V h

def move (V : K → ℂ) (h : K) (z : K) := V (z+h)

theorem UnitBound.diff {V : K → ℂ} (h : UnitBound V) (x : K) :
    UnitBound (Shifts.diff V x) := by
  intro z
  simp only [Shifts.diff,multiplicativeDerivative,norm_mul,norm_star]
  exact (mul_le_mul (h _) (h _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem diff_move (V : K → ℂ) (a h : K) : diff (move V a) h = move (diff V h) a := by
  funext z
  simp only [diff,move,multiplicativeDerivative,add_right_comm z h a]

variable [Fintype K] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]

def oneBox (X : ι → K) (V : K → ℂ) : ℝ :=
  𝔼 s, (𝔼 z, diff V (step X s) z).re

def two (X : ι → K) (Y : κ → K) (V : K → ℂ) : ℝ :=
  𝔼 t, oneBox X (diff V (step Y t))

def three (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) : ℝ :=
  𝔼 u, two X Y (diff V (step Z u))

def four (X : ι → K) (Y : κ → K) (Z : τ → K) (W : σ → K) (V : K → ℂ) : ℝ :=
  𝔼 v, three X Y Z (diff V (step W v))

theorem one_square (X : ι → K) (V : K → ℂ) :
    oneBox X V = 𝔼 z, ‖𝔼 i, V (z+X i)‖^2 := by
  unfold oneBox
  rw [pairs,mean_square_family_eq_cross_re (fun i z => V (z+X i)),expect_re]
  apply Finset.expect_congr rfl
  intro i _
  rw [expect_re]
  apply Finset.expect_congr rfl
  intro j _
  apply congrArg Complex.re
  refine Fintype.expect_equiv (Equiv.addRight (X i)) _ _ ?_ |>.symm
  intro z
  simp only [Equiv.coe_addRight,diff,multiplicativeDerivative,step]
  rw [show z+X i+(X j-X i) = z+X j by abel]

theorem one_nn (X : ι → K) (V : K → ℂ) : 0 ≤ oneBox X V := by
  rw [one_square]
  exact expect_nonneg fun _ _ => sq_nonneg _

theorem two_nn (X : ι → K) (Y : κ → K) (V : K → ℂ) : 0 ≤ two X Y V :=
  expect_nonneg fun _ _ => one_nn _ _

theorem three_nn (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) : 0 ≤ three X Y Z V :=
  expect_nonneg fun _ _ => two_nn _ _ _

theorem four_nn (X : ι → K) (Y : κ → K) (Z : τ → K) (W : σ → K) (V : K → ℂ) :
    0 ≤ four X Y Z W V := expect_nonneg fun _ _ => three_nn _ _ _ _

theorem two_move (X : ι → K) (Y : κ → K) (V : K → ℂ) (a : K) :
    two X Y (move V a) = two X Y V := by
  unfold two oneBox
  simp_rw [diff_move,move]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    congrArg Complex.re (Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl)

theorem two_comm (X : ι → K) (Y : κ → K) (V : K → ℂ) : two X Y V = two Y X V := by
  unfold two oneBox
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    congrArg (fun F : K → ℂ => (𝔼 z, F z).re) (multiplicativeDerivative_comm V _ _)

theorem three_comm (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) :
    three X Y Z V = three X Z Y V := by
  unfold three two
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    congrArg (oneBox X) (multiplicativeDerivative_comm V _ _)

theorem four_comm (X : ι → K) (Y : κ → K) (Z : τ → K) (W : σ → K) (V : K → ℂ) :
    four X Y Z W V = four X Y W Z V := by
  unfold four three
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    congrArg (two X Y) (multiplicativeDerivative_comm V _ _)

end Shifts

end
end
end Complements
