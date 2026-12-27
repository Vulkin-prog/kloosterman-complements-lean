module

public import KloostermanComplements.LogSlopes
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Monotone first differences of the four logarithms on an arbitrary subset -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

theorem slope_identity (hx : 0 < x) (hb : 0 < x+b) (ha : 0 < x+a)
    (hu : 0 < x+b+a) (t : ℝ) :
    t*(x⁻¹ + 1/(x+b+a) - 1/(x+b) - 1/(x+a)) =
      t*a*b*((x⁻¹ + (x+b+a)⁻¹) * (x+b)⁻¹ * (x+a)⁻¹) := by
  field_simp
  ring

theorem derivative_ratio (ha : 1 ≤ A) (hq : 1 ≤ q) (hi : Inside A q a b x)
    (hy : y ∈ Set.Icc x (x+1)) (t : ℝ) :
    HasDerivAt (logRatio t a b) (t*a*b*shape A q a b y) y := by
  obtain ⟨hl,hu,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hi
  obtain ⟨hx,hy⟩ := hy
  have ha' := zero_lt_one.trans_le ha
  have hq' := zero_lt_one.trans_le hq
  have hr := div_pos hq' ha'
  have hy₀ : 0 < y := by linarith
  have hy₁ : 0 < y+b+a := by linarith
  have hy₂ : 0 < y+b := by linarith
  have hy₃ : 0 < y+a := by linarith
  have h := hasDerivAt_id' y
  have hd := ((((Real.hasDerivAt_log hy₀.ne').add
      (((h.add_const b).add_const a).log hy₁.ne')).sub
      ((h.add_const b).log hy₂.ne')).sub ((h.add_const a).log hy₃.ne')).const_mul t
  rw [shape,wall_eq (x := y) (by linarith) (by linarith),
    wall_eq (x := y+b+a) (by linarith) (by linarith),
    wall_eq (x := y+b) (by linarith) (by linarith),
    wall_eq (x := y+a) (by linarith) (by linarith),
    ← slope_identity hy₀ hy₂ hy₃ hy₁]
  exact hd

theorem ratio_point (ha : 1 ≤ A) (hq : 1 ≤ q) (hi : Inside A q a b x)
    (t : ℝ) : ∃ y ∈ Set.Ioo x (x+1),
    logRatio t a b (x+1) - logRatio t a b x = t*a*b*shape A q a b y := by
  have he := fun y hy => derivative_ratio ha hq hi (y := y) hy t
  obtain ⟨y,hy,hs⟩ := exists_hasDerivAt_eq_slope (logRatio t a b)
    (fun z => t*a*b*shape A q a b z) (lt_add_one x)
    (fun y hy => (he y hy).continuousAt.continuousWithinAt)
    (fun y hy => he y (Set.Ioo_subset_Icc_self hy))
  exact ⟨y,hy,by simpa only [add_sub_cancel_left,div_one] using hs.symm⟩

def strength (q t a b : ℝ) := |t*a*b|/(4*q^3)

theorem decay_shape (ha : 1 ≤ A) (hq : 1 ≤ q) (ht : t*a*b ≠ 0)
    (hs : 4* |t*a*b| *A^3 < q^3)
    {r : ℕ → ℝ} (hr : ∀ i : ℕ, r i ∈ Set.Ioo (i:ℝ) (i+1)) :
    Decay (strength q t a b) (fun i => t*a*b*shape A q a b (r i)) := by
  have hp := zero_lt_one.trans_le hq
  have he := abs_pos.mpr ht
  have hu (i : ℕ) := shape_bounds ha hp a b (r i)
  have hc (i : ℕ) : 0 ≤ shape A q a b (r i) := le_trans (by positivity) (hu i).1
  refine ⟨by unfold strength; positivity,?_,?_,?_⟩
  · intro i
    rw [abs_mul,abs_of_nonneg (hc i)]
    exact le_trans (le_of_eq (by unfold strength;ring))
      (mul_le_mul_of_nonneg_left (hu i).1 he.le)
  · intro i
    rw [abs_mul,abs_of_nonneg (hc i)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu i).2 he.le) ?_
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  intro i
  have hle : r i ≤ r (i+1) := by
    have hh := (hr (i+1)).1
    rw [Nat.cast_succ] at hh
    exact (hr i).2.le.trans hh.le
  rw [← mul_sub,abs_mul (t*a*b),abs_mul (t*a*b),abs_mul (t*a*b),abs_of_nonneg (hc i),
    abs_of_nonneg (hc (i+1)),abs_of_nonneg (sub_nonneg.mpr (shape_anti ha hp a b hle)),mul_sub]

theorem decay_tracks {w : ℕ → ℂ} {N : ℕ} (ha : 1 ≤ A) (hq : 1 ≤ q)
    (ht : t*a*b ≠ 0) (hs : 4* |t*a*b| *A^3 < q^3)
    (hi : ∀ i ∈ range N, w i ≠ 0 → Inside A q a b i) :
    ∃ d, Decay (strength q t a b) d ∧ Tracks N w (fun i => logRatio t a b i) d := by
  have he (i : ℕ) : ∃ y ∈ Set.Ioo (i:ℝ) (i+1),
      i ∈ range N → w i ≠ 0 →
      logRatio t a b ↑(i+1:ℕ) - logRatio t a b i = t*a*b*shape A q a b y := by
    by_cases h : i ∈ range N ∧ w i ≠ 0
    · obtain ⟨y,hy,hu⟩ := ratio_point ha hq (hi i h.1 h.2) t
      exact ⟨y,hy,fun _ _ => by rwa [Nat.cast_succ]⟩
    exact ⟨i+1/2,⟨by linarith, by linarith⟩,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose r hr hh using he
  exact ⟨_,decay_shape ha hq ht hs hr,hh⟩

end Mellin

end
end
end Complements
