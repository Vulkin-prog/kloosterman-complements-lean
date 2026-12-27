module

public import KloostermanComplements.Gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The loss from short ratios and large common divisors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {m : ℤ}

theorem Setting.upper_y (w : Setting) : w.upper ≤ w.Y^2 := by
  rw [Setting.upper,sq]
  exact mul_le_mul_of_nonneg_left (w.fits (by decide)) w.yp.le

theorem Setting.dyad_small {M : ℝ} (hb : balanced w.Y w.x M) (hm : m ∈ dyad M) :
    |(m:ℝ)| ≤ w.Y^256 := by
  rw [abs_of_pos (by exact_mod_cast w.positive hb hm)]
  exact ((w.bounds hb hm).2.trans w.upper_y).trans (pow_le_pow_right₀ w.yone (by decide))

theorem Setting.long_one (w : Setting) : 1 ≤ w.L/w.H :=
  (one_le_div w.Hpos).mpr w.Hle

theorem common_count {s : Finset ℤ} (hm : m ∈ dyad w.M)
    (h : ∀ i ∈ s, |(i:ℝ)| ≤ w.x^11*w.L ∧ w.H < (m.gcd i:ℝ)) :
    (s.card:ℝ) ≤ w.x^14*(w.L/w.H) := by
  have hx := w.xp
  have hl := w.Lpos
  have hh := w.Hpos
  have hd := ways_dvd w (fun z => (m.gcd z:ℤ)) (w.positive w.mRange hm).ne'
    (Setting.dyad_small w.mRange hm) (s := s) fun _ _ => Int.gcd_dvd_left _ _
  let R := w.x^11*(w.L/w.H)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w.xone) w.long_one
  refine (price h hd (V := 6*R) (by unfold R;positivity) ?_).trans ?_
  · intro a ha t ht
    have hg (i : ℤ) (hi : i ∈ t) : (m.gcd a:ℤ) ∣ i := by
      have hh' : (m.gcd i:ℤ) = m.gcd a := (ht i hi).2
      rw [← hh'];exact Int.gcd_dvd_right _ _
    have hu := separated (s := t) id w.Hpos hr
      (fun i hi => (ht i hi).1.1.trans_eq (by unfold R;field_simp))
      fun i hi j hj hn => ha.2.le.trans (by
        have h1 := gap_of_dvd hn (dvd_sub (hg i hi) (hg j hj))
        simpa only [Int.cast_natCast,Nat.abs_cast] using h1)
    exact hu.finish fun _ _ _ _ he => he
  · have hR : 0 ≤ R := by linarith
    calc
      _ = 6*(w.x^2*R) := by ring
      _ ≤ w.x*(w.x^2*R) := by gcongr;linarith [w.big]
      _ = _ := by unfold R;ring

theorem ways_bad_ratio {s : Finset Link} (hm : m ∈ dyad w.M)
    (h : ∀ i ∈ s, Linked w i ∧ i.1.m = m ∧ ¬ regular w i) :
    Ways s ratio (w.x^15*(w.L/w.H)) := by
  have hx := w.xp
  have hl := w.Lpos
  have hh := w.Hpos
  let t := s.image ratio
  have ha : ((t.filter (fun z : ℤ => |(z:ℝ)| < w.L/w.H)).card:ℝ) ≤ 3*(w.L/w.H) :=
    (Nat.cast_le.mpr (card_le_card (fun i hi => mem_axis.mpr (mem_filter.mp hi).2.le))).trans
      (axis_size w.long_one)
  have hb : ((t.filter (fun z : ℤ => ¬ |(z:ℝ)| < w.L/w.H)).card:ℝ) ≤ w.x^14*(w.L/w.H) := by
    refine common_count hm ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hh',hm',hc⟩ := h i hi
    refine ⟨hh'.ratio_size,lt_of_not_ge fun hg => hc ⟨le_of_not_gt he,?_⟩⟩
    rwa [hm']
  refine (FreeNumerator.count_or (fun z : ℤ => |(z:ℝ)| < w.L/w.H) ha hb).trans ?_
  calc
    _ ≤ 4*w.x^14*(w.L/w.H) := by
      rw [← add_mul]
      gcongr;linarith [one_le_pow₀ (n := 14) w.xone]
    _ ≤ w.x*w.x^14*(w.L/w.H) := by gcongr;linarith [w.big]
    _ = _ := by ring

end Amplification

end
end
end Complements
