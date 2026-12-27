module

public import KloostermanComplements.SmallSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing on a fibre of a primitive linear form -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane Plane.Columns Amplification

variable {ι : Type*} {s : Finset ι} {R H : ℝ} {a : Point}
variable {T : ℝ} {u v : ℤ}

def ordinate (a x : Point) := a.2*x.2-a.1*x.1

theorem fiber_side (hp : 0 < H) (ht : H ≤ T) (hu : H ≤ |(u:ℝ)|)
    (hc : IsCoprime u v) (x y : ι → ℤ)
    (hb : ∀ i ∈ s, |(y i:ℝ)| ≤ T)
    (he : ∀ i ∈ s, ∀ j ∈ s, u*(x i-x j) = v*(y i-y j))
    (hi : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j → i = j) :
    (s.card:ℝ) ≤ 6*(T/H) := by
  have hn : u ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,abs_zero] at hu
    exact hp.not_ge hu
  refine (separated y hp ((one_le_div hp).mpr ht) (s := s)
    (fun i h => (hb i h).trans_eq (div_mul_cancel₀ _ hp.ne').symm) ?_).finish ?_
  · intro i h j k hg
    exact hu.trans (gap_of_dvd hg (hc.dvd_of_dvd_mul_left ⟨_,(he i h j k).symm⟩))
  · intro i h j k hg
    apply hi i h j k _ hg
    have hh := he i h j k
    rw [hg,sub_self,mul_zero] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

theorem reduce_eq {x y : Point} (ha : a ≠ 0) (he : ordinate a x = ordinate a y) :
    (redPair a).1*(x.1-y.1) = (redPair a).2*(x.2-y.2) := by
  have hp := Columns.content_pos ha
  have he' : ordinate ((content a:ℤ) • redPair a) x =
      ordinate ((content a:ℤ) • redPair a) y := by rw [red_mul,he]
  simp only [ordinate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he'
  apply mul_left_cancel₀ (show (content a:ℤ) ≠ 0 by positivity)
  linarith

theorem slope_fiber (ha : a ≠ 0) (hp : 0 < H) (ht : H ≤ T)
    (hu : H ≤ size (redPair a)) (x : ι → Point) (hb : ∀ i ∈ s, size (x i) ≤ T)
    (he : ∀ i ∈ s, ∀ j ∈ s, ordinate a (x i) = ordinate a (x j))
    (hi : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j) : (s.card:ℝ) ≤ 6*(T/H) := by
  have hh (i : ι) (h : i ∈ s) (j : ι) (k : j ∈ s) := reduce_eq ha (he i h j k)
  have hc : IsCoprime (redPair a).1 (redPair a).2 := red_primitive ha
  rcases le_max_iff.mp hu with hm|hm
  · exact fiber_side hp ht hm hc (fun i => (x i).1) (fun i => (x i).2)
      (fun i h => (size_snd _).trans (hb i h)) hh
      (fun i h j k hu hv => hi i h j k (Prod.ext hu hv))
  · exact fiber_side hp ht hm hc.symm (fun i => (x i).2) (fun i => (x i).1)
      (fun i h => (size_fst _).trans (hb i h)) (fun i h j k => (hh i h j k).symm)
      (fun i h j k hu hv => hi i h j k (Prod.ext hv hu))

end Shifts

end
end
end Complements
