module

public import KloostermanComplements.GcdGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting matrices at prescribed first column and prescribed minor -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Frame := Point × Point

def volume (z : Frame) := det z.2 z.1

structure Surface (w : Setting) (z : Frame) : Prop where
  m : z.2.1 ∈ dyad w.M
  m' : z.2.2 ∈ dyad w.M
  b : |(z.1.1:ℝ)| ≤ 257*w.L*w.M
  small : |(volume z:ℝ)| ≤ w.x^23*w.L
  nz : volume z ≠ 0

def content (x : Point) := x.1.gcd x.2

variable {w : Setting} {s : Finset Frame} {x : Point} {D : ℤ}

theorem content_dvd (z : Frame) : (content z.2:ℤ) ∣ volume z :=
  dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem volume_step {i j : Frame} (hi : i.2 = x) (hj : j.2 = x) (he : volume i = volume j) :
    x.2*(i.1.1-j.1.1) = x.1*(i.1.2-j.1.2) := by
  simp only [volume,det,hi,hj] at he
  linarith

theorem content_pos (w : Setting) (hm : x.1 ∈ dyad w.M) : 0 < (content x:ℝ) := by
  exact_mod_cast Int.gcd_pos_of_ne_zero_left x.2 (w.positive w.mRange hm).ne'

theorem frame_fixed (hm : x.1 ∈ dyad w.M)
    (h : ∀ i ∈ s, Surface w i ∧ i.2 = x ∧ volume i = D) :
    (s.card:ℝ) ≤ 6*(257*w.L*content x) := by
  have hc := content_pos w hm
  have hp := w.lower_pos.trans_le w.mRange.1
  have hu : 1 ≤ 257*w.L*content x := by
    apply one_le_mul_of_one_le_of_one_le
    · linarith [w.xL,w.big]
    · have h' : 0 < content x := by exact_mod_cast hc
      exact_mod_cast h'
  have step (i : Frame) (hi : i ∈ s) (j : Frame) (hj : j ∈ s) :=
    volume_step (h i hi).2.1 (h j hj).2.1 ((h i hi).2.2.trans (h j hj).2.2.symm)
  refine (separated (s := s) (fun z : Frame => z.1.1)
    (div_pos hp hc) hu ?_ ?_).finish ?_
  · exact fun i hi => (h i hi).1.b.trans_eq (by field_simp)
  · intro i hi j hj hn
    have hh := gcd_gap (w.positive w.mRange hm).ne' hn ⟨_,step i hi j hj⟩
    rw [Int.gcd_comm] at hh
    rw [div_le_iff₀ hc,mul_comm]
    exact ((mem_dyad.mp hm).1.le.trans (le_abs_self _)).trans hh
  · intro i hi j hj he
    have ht := step i hi j hj
    change i.1.1 = j.1.1 at he
    rw [he,sub_self,mul_zero] at ht
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (w.positive w.mRange hm).ne')
    exact Prod.ext (Prod.ext he he') ((h i hi).2.1.trans (h j hj).2.1.symm)

theorem volume_choices {a : Frame} (ha : Surface w a)
    (h : ∀ i ∈ s, Surface w i ∧ i.2 = a.2) :
    Ways s volume (6*(w.x^23*w.L/(content a.2:ℝ))) := by
  have hc := content_pos w ha.m
  have hu : 1 ≤ w.x^23*w.L/(content a.2:ℝ) := by
    rw [one_le_div hc]
    have hh := real_dvd ha.nz (content_dvd a)
    rw [Int.cast_natCast,Nat.abs_cast] at hh
    exact hh.trans ha.small
  have hd (i : Frame) (hi : i ∈ s) : (content a.2:ℤ) ∣ volume i := by
    rw [← (h i hi).2];exact content_dvd i
  refine separated volume hc hu ?_ ?_
  · exact fun i hi => (h i hi).1.small.trans_eq (by field_simp)
  · intro i hi j hj hn
    simpa only [Int.cast_natCast,Nat.abs_cast] using gap_of_dvd hn (dvd_sub (hd i hi) (hd j hj))

theorem frame_column {a : Frame} (ha : Surface w a)
    (h : ∀ i ∈ s, Surface w i ∧ i.2 = a.2) :
    (s.card:ℝ) ≤ w.x^24*w.L^2 := by
  have hc := content_pos w ha.m
  have hl := w.Lpos
  have hx := w.xp
  refine (price h (volume_choices ha h) (V := 6*(257*w.L*content a.2))
    (by positivity) ?_).trans ?_
  · intro b _ t ht
    exact frame_fixed ha.m (D := volume b) fun i hi =>
      ⟨(ht i hi).1.1,(ht i hi).1.2,(ht i hi).2⟩
  · calc
      _ = 9252*(w.x^23*w.L^2) := by field_simp;ring
      _ ≤ w.x*(w.x^23*w.L^2) := by gcongr;linarith [w.big]
      _ = _ := by ring

theorem frame_bound (h : ∀ i ∈ s, Surface w i) :
    (s.card:ℝ) ≤ w.Y^2*w.x^36*w.L^2 := by
  have hx := w.xp
  have hl := w.Lpos
  have ha := ways_box (fun i : Frame => i.2.1) w.mRange (s := s) fun i hi => (h i hi).m
  have hb := ways_box (fun i : Frame => i.2.2) w.mRange (s := s) fun i hi => (h i hi).m'
  have hu : Ways s Prod.snd (w.upper*w.upper) := ha.pair hb
  refine (price h hu (V := w.x^24*w.L^2) (by positivity) ?_).trans_eq
    (by unfold Setting.upper;ring)
  exact fun _ ha _ ht => frame_column ha ht

end Amplification

end
end
end Complements
