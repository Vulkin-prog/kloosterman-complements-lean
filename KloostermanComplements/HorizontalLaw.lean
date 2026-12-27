module

public import KloostermanComplements.TentOperator
public import KloostermanComplements.KernelLaw
public import KloostermanComplements.HorizontalModes
public import KloostermanComplements.ProgressionInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adding a positive horizontal step with controlled frequency support -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}
variable {r D : ℝ}

def slide (q : ℤ) (y : ZMod p) : Cylinder h p := (0,(q:ZMod p)*y)

def thick (r : ℝ) (q : ℤ) (F : Cylinder h p → ℝ) :=
  ∑ y : ZMod p, weight (order p r) y * F (slide q y)

def augment (h p : ℕ) [NeZero h] [NeZero p] (r D : ℝ) : Kernel (Cylinder h p) where
  run F := ∑ q ∈ denominators D, 6 * thick r q F
  mono hle := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (sum_le_sum
    fun _ _ => mul_le_mul_of_nonneg_left (hle _) (weight_nn ..)) (by norm_num)
  add F G := by simp only [thick,mul_add,sum_add_distrib]
  mul c F := by
    unfold thick
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_left_comm c]
    refine congrArg (fun z : ℝ => 6*z) ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem augment_mass (h : ℕ) [NeZero h] (hd : 1 ≤ D) (hw : Width p r) :
    (augment h p r D).mass ≤ 12288*D := by
  simp only [Kernel.mass,augment,thick,mul_one,hw.mass,sum_const,nsmul_eq_mul]
  linarith [den_card hd]

theorem complex_thick (r : ℝ) (q : ℤ) (ξ : ZMod p) (z : ℂ) :
    ∑ y, (weight (order p r) y:ℂ) * (z*star (wave ξ ((q:ZMod p)*y))) =
      (mask r 0 ((q:ZMod p)*ξ):ℂ)*z := by
  have he := congrArg (star : ℂ → ℂ) (tent_scaled (order p r) q ξ)
  simp only [star_sum,star_mul,Complex.star_def,Complex.conj_ofReal] at he
  rw [mask_zero_center,← he,sum_mul]
  exact sum_congr rfl fun y _ => by rw [Complex.star_def];ring

theorem thick_mode (r : ℝ) (q : ℤ) (ξ : ZMod p) (F : ZMod h → ℂ)
    (u : Cylinder h p) :
    thick r q (fun v => (modeDiff F ξ (u+v)).re) =
      mask r 0 ((q:ZMod p)*ξ) * (modeDiff F ξ u).re := by
  have he := congrArg Complex.re (complex_thick r q ξ (modeDiff F ξ u))
  have aux (u : ℝ) (v : ℂ) : ((u:ℂ)*v).re = u*v.re := by simp
  simp only [Complex.re_sum,aux] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun y _ => ?_
  simp only [slide,modeDiff,Prod.fst_add,Prod.snd_add,add_zero,wave_shift,star_mul]
  rw [mul_comm (star (wave ξ ((q:ZMod p)*y))),mul_assoc]

def majorant (r D : ℝ) (ξ : ZMod p) :=
  ∑ q ∈ denominators D, 6*mask r 0 ((q:ZMod p)*ξ)

theorem augment_mode (r D : ℝ) (ξ : ZMod p) (F : ZMod h → ℂ)
    (u : Cylinder h p) :
    (augment h p r D).run (fun v => (modeDiff F ξ (u+v)).re) =
      majorant r D ξ * (modeDiff F ξ u).re := by
  simp only [augment,majorant,thick_mode,sum_mul,mul_assoc]

omit [NeZero p] in
theorem majorant_nn (r D : ℝ) (ξ : ZMod p) : 0 ≤ majorant r D ξ :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (mask_nn ..)

theorem majorant_high (hw : Width p r) {ξ : ZMod p} (hh : ¬ offArcs D r (frac ξ)) :
    1 ≤ majorant r D ξ := by
  unfold offArcs at hh
  simp only [not_forall,not_not] at hh
  obtain ⟨q,hq,hn⟩ := hh
  refine le_trans ?_ (single_le_sum (f := fun q : ℤ => 6*mask r 0 ((q:ZMod p)*ξ))
    (fun _ _ => mul_nonneg (by norm_num) (mask_nn ..)) hq)
  have he : Near (frac ((q:ZMod p)*ξ)-0) r := by
    rw [sub_zero,swap_near (mod_mul ..)]
    exact hn
  linarith [mask_lower hw he]

end Spectrum

end
end
end Complements
