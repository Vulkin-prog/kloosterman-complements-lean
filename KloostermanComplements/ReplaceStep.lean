module

public import KloostermanComplements.RawStep
public import KloostermanComplements.HorizontalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Replacing one step through a one-dimensional Fourier expansion -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}

def stepLaw (h R T : ℕ) (θ : ZMod p) : Kernel (Cylinder h p) where
  run F := raw R T θ F
  mono hle := expect_le_expect fun _ _ => hle _
  add _ _ := expect_add_distrib _ _ _
  mul _ _ := (mul_expect _ _ _).symm

def Kernel.plus {K : Type*} [AddCommGroup K] (A B : Kernel K) : Kernel K where
  run F := A.run (fun x => B.run fun y => F (x+y))
  mono hle := A.mono fun _ => B.mono fun _ => hle _
  add F G := by simp_rw [B.add,A.add]
  mul c F := by simp_rw [B.mul,A.mul]

theorem Kernel.mass_plus {K : Type*} [AddCommGroup K] (A B : Kernel K) :
    (A.plus B).mass = B.mass * A.mass := A.const _

def tilted (h R T : ℕ) [NeZero h] (θ : ZMod p) (r D : ℝ) :=
  (stepLaw h R T θ).plus (augment h p r D)

variable [NeZero R] [NeZero T] {D r : ℝ}

omit [NeZero p] in
theorem step_mass (h : ℕ) (θ : ZMod p) :
    (stepLaw h R T θ).mass = 1 := Fintype.expect_const _

theorem tilt_mass (h R T : ℕ) [NeZero h] [NeZero R] [NeZero T] (θ : ZMod p)
    (hd : 1 ≤ D) (hw : Width p r) : (tilted h R T θ r D).mass ≤ 12288*D := by
  rw [tilted,Kernel.mass_plus,step_mass,mul_one]
  exact augment_mass _ hd hw

theorem tilt_mode (h R T : ℕ) [NeZero h] (θ : ZMod p) (r D : ℝ)
    (ξ : ZMod p) (F : ZMod h → ℂ) :
    (tilted h R T θ r D).run (fun u => (modeDiff F ξ u).re) =
      majorant r D ξ * (stepLaw h R T θ).run (fun u => (modeDiff F ξ u).re) := by
  unfold tilted Kernel.plus
  simp only [augment_mode,Kernel.mul]

structure Ready (p R T : ℕ) (D r : ℝ) : Prop where
  d : 1 ≤ D
  t : 24*D ≤ T
  n : 8192*D^2 ≤ R
  arc : 48*D^2/(T*R) ≤ r
  width : Width p r

theorem mode_replace (θ ξ : ZMod p) (V : Cylinder h p → ℂ) (hr : Ready p R T D r) :
    (stepLaw h R T θ).run (fun u => (modeDiff (column V ξ) ξ u).re) ≤
      (tilted h R T θ r D).run (fun u => (modeDiff (column V ξ) ξ u).re) +
      energy (column V ξ) * (1/D) := by
  rw [tilt_mode]
  have dp := zero_lt_one.trans_le hr.d
  have he : 0 ≤ (stepLaw h R T θ).run (fun u => (modeDiff (column V ξ) ξ u).re) :=
    raw_positive R T θ ξ V
  by_cases ho : offArcs D r (frac ξ)
  · exact (minor_mode θ ξ (column V ξ) hr.d hr.t hr.n hr.arc ho).trans
      (le_add_of_nonneg_left (mul_nonneg (majorant_nn ..) he))
  exact (le_mul_of_one_le_left he (majorant_high hr.width ho)).trans
    (le_add_of_nonneg_right (mul_nonneg (energy_nn _) (by positivity)))

theorem replace_one (θ : ZMod p) {V : Cylinder h p → ℂ} (hv : UnitBound V)
    (hr : Ready p R T D r) :
    (stepLaw h R T θ).run (delta V) ≤ (tilted h R T θ r D).run (delta V) + 1/D := by
  have he := sum_le_sum (s := univ) (fun ξ _ => mode_replace θ ξ V hr)
  rw [sum_add_distrib,← sum_mul] at he
  have de : delta V = fun u => ∑ ξ, (modeDiff (column V ξ) ξ u).re := funext (delta_expand V)
  have dp := zero_lt_one.trans_le hr.d
  rw [de,Kernel.run_sum,Kernel.run_sum]
  exact he.trans (add_le_add_right (mul_le_of_le_one_left (by positivity) (total_energy hv)) _)

end Spectrum

end
end
end Complements
