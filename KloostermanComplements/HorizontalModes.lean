module

public import KloostermanComplements.CyclicTransform
public import KloostermanComplements.HorizontalBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decomposing correlations into positive horizontal modes -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}

def row (V : Cylinder h p → ℂ) (m : ZMod h) (ξ : ZMod p) :=
  ft (fun x => V (m,x)) ξ

def column (V : Cylinder h p → ℂ) (ξ : ZMod p) (m : ZMod h) := row V m ξ

def mode (V : Cylinder h p → ℂ) (ξ : ZMod p) (z : Cylinder h p) :=
  row V z.1 ξ * wave ξ z.2

def energy (F : ZMod h → ℂ) : ℝ := 𝔼 m, ‖F m‖^2

def corr (F : ZMod h → ℂ) (a : ZMod h) := 𝔼 m, F m * star (F (m+a))

def modeDiff (F : ZMod h → ℂ) (ξ : ZMod p) (u : Cylinder h p) :=
  corr F u.1 * star (wave ξ u.2)

variable {V : Cylinder h p → ℂ}

omit [NeZero h] in
theorem row_mass (hv : UnitBound V) (m : ZMod h) : (∑ ξ, ‖row V m ξ‖^2) ≤ 1 :=
  mass (fun x => hv (m,x))

theorem total_energy (hv : UnitBound V) : (∑ ξ, energy (column V ξ)) ≤ 1 := by
  unfold energy
  rw [← expect_sum_comm]
  exact (expect_le_expect (fun m _ => row_mass hv m)).trans_eq (Fintype.expect_const _)

theorem energy_nn (F : ZMod h → ℂ) : 0 ≤ energy F :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem corr_bound (F : ZMod h → ℂ) (a : ZMod h) : ‖corr F a‖ ≤ energy F := by
  have he := norm_expect_mul_star_sq_le F (fun m => F (m+a))
  rw [Fintype.expect_equiv (Equiv.addRight a) (fun m => ‖F (m+a)‖^2)
    (fun m => ‖F m‖^2) (fun _ => rfl)] at he
  exact le_of_sq_le_sq (he.trans_eq (sq (energy F)).symm) (energy_nn F)

theorem mode_value (V : Cylinder h p → ℂ) (ξ : ZMod p) (u : Cylinder h p) :
    delta (mode V ξ) u = (modeDiff (column V ξ) ξ u).re := by
  rw [delta,pairs,modeDiff,corr,expect_mul]
  refine congrArg Complex.re (expect_congr rfl fun m _ => ?_)
  rw [← Fintype.expect_const (ι := ZMod p)
    (column V ξ m * star (column V ξ (m+u.1)) * star (wave ξ u.2))]
  refine expect_congr rfl fun x _ => ?_
  simp only [diff,multiplicativeDerivative,mode,Prod.fst_add,Prod.snd_add,wave_shift,star_mul,
    column]
  conv_rhs => rw [← mul_one (_*_),← wave_diag ξ x]
  ring

theorem delta_expand (V : Cylinder h p → ℂ) (u : Cylinder h p) :
    delta V u = ∑ ξ, (modeDiff (column V ξ) ξ u).re := by
  unfold delta modeDiff corr
  simp only [expect_mul,expect_re,← expect_sum_comm]
  rw [pairs]
  refine expect_congr rfl fun m _ => ?_
  rw [← expect_re,← Complex.re_sum]
  refine congrArg Complex.re ?_
  change (𝔼 x, V (m,x) * star (V (m+u.1,x+u.2))) = _
  rw [pairing (fun x => V (m,x)) (fun x => V (m+u.1,x+u.2))]
  refine sum_congr rfl fun ξ _ => ?_
  rw [ft_shift (fun x => V (m+u.1,x)),star_mul]
  unfold column row
  ring

end Spectrum

end
end
end Complements
