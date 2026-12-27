module

public import KloostermanComplements.HorizontalModes
public import KloostermanComplements.ProgressionInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging a sloped difference in only one Fourier variable -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}

abbrev Sample (R T : ℕ) := Fin R × Fin T × Fin T

def jump (h : ℕ) (θ : ZMod p) (e : Sample R T) :=
  step (Shifts.slope h T θ e.1) e.2

def gap (e : Fin T × Fin T) := index e.2-index e.1

omit [NeZero p] in
theorem jump_eq (h : ℕ) (θ : ZMod p) (i : Fin R) (e : Fin T × Fin T) :
    jump h θ (i,e) =
      ((gap e:ZMod h),-(θ+(index i:ZMod p))*(gap e:ZMod p)) := by
  simp only [jump,step,Shifts.slope,gap,Prod.mk_sub_mk,Int.cast_sub,mul_sub]

def raw (R T : ℕ) (θ : ZMod p) (F : Cylinder h p → ℝ) :=
  𝔼 e : Sample R T, F (jump h θ e)

theorem raw_one (R T : ℕ) (θ : ZMod p) (V : Cylinder h p → ℂ) :
    raw R T θ (delta V) = 𝔼 i : Fin R, oneBox (Shifts.slope h T θ i) V := by
  rw [raw,pairs]
  rfl

theorem raw_positive (R T : ℕ) (θ ξ : ZMod p) (V : Cylinder h p → ℂ) :
    0 ≤ raw R T θ (fun u => (modeDiff (column V ξ) ξ u).re) := by
  simp_rw [← mode_value,raw_one]
  exact expect_nonneg fun _ _ => one_nn _ _

theorem raw_mode (R : ℕ) (θ ξ : ZMod p) (F : ZMod h → ℂ) (e : Fin T × Fin T) :
    (𝔼 i : Fin R, modeDiff F ξ (jump h θ (i,e))) =
      corr F (gap e) * wave ξ (θ*(gap e:ZMod p)) *
        progression R (gap e*frac ξ) := by
  unfold progression
  rw [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [modeDiff,jump_eq,mul_assoc]
  simp only [neg_mul]
  have hw (x : ZMod p) : star (wave ξ (-x)) = wave ξ x := by
    rw [wave_comm ξ,wave_neg,star_star,wave_comm]
  rw [hw,add_mul,wave_shift,← Int.cast_mul,wave_frac,Int.cast_mul,mul_assoc]

theorem raw_mode_bound (R : ℕ) (θ ξ : ZMod p) (F : ZMod h → ℂ) (e : Fin T × Fin T) :
    (𝔼 i : Fin R, (modeDiff F ξ (jump h θ (i,e))).re) ≤
      energy F * ‖progression R (frac ξ * index e.2 + -(frac ξ * index e.1))‖ := by
  rw [← expect_re,raw_mode]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,wave_norm,mul_one,gap,Int.cast_sub,Int.cast_sub,
    show ((index e.2:ℝ)-index e.1)*frac ξ =
      frac ξ*index e.2 + -(frac ξ*index e.1) by ring]
  exact mul_le_mul_of_nonneg_right (corr_bound _ _) (norm_nonneg _)

variable [NeZero R] [NeZero T] {D r : ℝ}

omit [NeZero R] in
theorem sample_mean {E : ℝ} (G : Sample R T → ℝ)
    (F : ℝ → ℝ) (u : ℝ) (he : 0 ≤ E)
    (ha : ∀ a b : Fin T, (𝔼 i : Fin R, G (i,a,b)) ≤ E * F (u*index b+ -(u*index a)))
    (hb : ∀ v : ℝ, (𝔼 b : Fin T, F (u*index b+v)) ≤ 1/D) :
    (𝔼 e, G e) ≤ E * (1/D) := by
  rw [pairs,expect_comm,pairs]
  calc
    _ ≤ 𝔼 _ : Fin T, E*(1/D) := by
      refine expect_le_expect fun a _ => ?_
      refine (expect_le_expect fun b _ => ha a b).trans ?_
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (hb _) he
    _ = _ := Fintype.expect_const _

theorem minor_mode (θ ξ : ZMod p) (F : ZMod h → ℂ)
    (hd : 1 ≤ D) (ht : 24*D ≤ T) (hr : 8192*D^2 ≤ R)
    (hw : 48*D^2/(T*R) ≤ r) (ho : offArcs D r (frac ξ)) :
    raw R T θ (fun u => (modeDiff F ξ u).re) ≤ energy F * (1/D) := by
  exact sample_mean (fun e => (modeDiff F ξ (jump h θ e)).re) (fun u => ‖progression R u‖)
    (frac ξ) (energy_nn F) (fun a b => raw_mode_bound R θ ξ F (a,b))
    (fun v => minor_mean hd ht hr hw ho v)

end Spectrum

end
end
end Complements
