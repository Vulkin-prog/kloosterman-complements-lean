module

public import KloostermanComplements.BoxConjugate
public import KloostermanComplements.ShiftEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 6.1 for cyclic rows and arbitrary horizontal modulus -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Cylinder (h p : ℕ) := ZMod h × ZMod p

variable {h p T R : ℕ}

def baseLine (h : ℕ) (θ : ZMod p) : ℤ →+ Cylinder h p :=
  AddMonoidHom.mk' (fun t => ((t:ZMod h),-θ*(t:ZMod p))) (by intro a b; simp [mul_add])

def horizontalLine (h p : ℕ) : ℤ →+ Cylinder h p :=
  AddMonoidHom.mk' (fun t => (0,(t:ZMod p))) (by intro a b;simp)

def slope (h T : ℕ) (θ : ZMod p) (i : Fin R) (t : Fin T) : Cylinder h p :=
  ((index t:ZMod h),-(θ+(index i:ZMod p))*(index t:ZMod p))

theorem shear_slope (h T : ℕ) (θ : ZMod p) :
    slope (R := R) h T θ = shear T (baseLine h θ) (horizontalLine h p) := by
  funext i t
  change _ = ((index t:ZMod h),-θ*(index t:ZMod p))-
    ((0:ZMod h),((index i*index t:ℤ):ZMod p))
  simp only [slope,Prod.mk_sub_mk,sub_zero,Int.cast_mul]
  congr 1
  ring

variable [NeZero h] [NeZero p]

def shifted (V : Cylinder h p → ℂ) (y : ℤ) := deltaPlus V (0,(y:ZMod p))

def hMean (T R : ℕ) (θ : ZMod p) (V : Cylinder h p → ℂ) (U : ℝ) :=
  𝔼 y ∈ Plane.axis U, independent (slope (R := R) h T θ) (shifted V y)

theorem hMean_eq (θ : ZMod p) (V : Cylinder h p → ℂ) (U : ℝ) :
    hMean T R θ V U =
      horizontalMean (slope (R := R) h T θ) (horizontalLine h p) V U := by
  unfold hMean horizontalMean independent shifted
  simp_rw [pos_star,three_star]
  rfl

theorem hMean_nn (θ : ZMod p) (V : Cylinder h p → ℂ) (U : ℝ) : 0 ≤ hMean T R θ V U := by
  rw [hMean_eq]
  exact horizontal_nn _ _ _ _

variable [NeZero R]

def bTwo (T R : ℕ) (θ θ' : ZMod p) (V : Cylinder h p → ℂ) :=
  shared (slope (R := R) h T θ') (slope h T θ) V

theorem finite_shifts [NeZero T] (θ θ' : ZMod p) {V : Cylinder h p → ℂ} {U : ℝ}
    (hv : UnitBound V) (hr : R ≤ T) (hu : 2*R*T ≤ U) :
    bTwo T R θ θ' V^64 ≤ 1/(R:ℝ)^2 + √(23328*U/(T*R)*hMean T R θ' V U) := by
  rw [hMean_eq,bTwo,shear_slope h T θ]
  exact three_shift _ _ _ hr hu hv

theorem short_window [NeZero T] (θ θ' : ZMod p) {V : Cylinder h p → ℂ}
    (hv : UnitBound V) (hr : R ≤ T) :
    bTwo T R θ θ' V^64 ≤ 1/(R:ℝ)^2 + 216*√(hMean T R θ' V (2*R*T)) := by
  have hp : (0:ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have ht := hp.trans_le (show (R:ℝ) ≤ T by exact_mod_cast hr)
  refine (finite_shifts θ θ' hv hr le_rfl).trans_eq ?_
  rw [show (23328:ℝ)*(2*R*T)/(T*R) = 216^2 by field_simp;norm_num,
    sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 216)]

theorem lemma_6_1 {M : ℝ} (hm : 800 ≤ M) (hr : R ≤ ⌊M/400⌋₊)
    (θ θ' : ZMod p) {V : Cylinder h p → ℂ} (hv : UnitBound V) :
    bTwo ⌊M/400⌋₊ R θ θ' V^64 ≤
      1/(R:ℝ)^2 + 12219*√(hMean ⌊M/400⌋₊ R θ' V (8*M*R)) := by
  let T := ⌊M/400⌋₊
  have hp : (0:ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have ht : (0:ℝ) < T := hp.trans_le (by exact_mod_cast hr)
  have hl : M ≤ 800*T := by unfold T; linarith [Nat.lt_floor_add_one (M/400)]
  have hu : 2*T ≤ 8*M := by
    unfold T
    linarith [Nat.floor_le (show 0 ≤ M/400 by linarith)]
  have : NeZero ⌊M/400⌋₊ := ⟨Nat.ne_of_gt ((Nat.pos_of_ne_zero (NeZero.ne R)).trans_le hr)⟩
  have hw : 2*R*(T:ℝ) ≤ 8*M*R := by linarith [mul_le_mul_of_nonneg_right hu hp.le]
  have hc : (23328:ℝ)*(8*M*R)/(T*R) ≤ 12219^2 := by field_simp;linarith
  refine (finite_shifts θ θ' hv hr hw).trans ?_
  refine add_le_add_right ?_ _
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc (hMean_nn ..))).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 12219)]

end Shifts

end
end
end Complements
