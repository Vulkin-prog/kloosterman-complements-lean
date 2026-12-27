module

public import KloostermanComplements.MinorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of losing independence inside one pair of forms -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Duo} {e y : Link}

theorem count_last {V : ℝ} (hv : 0 ≤ V) (P : Duo → Prop)
    (h : ∀ z ∈ s, Twice w z ∧ P z)
    (h' : ∀ a, Good w a → ∀ t : Finset Link,
      (∀ i ∈ t, Twice w (a,i) ∧ P (a,i)) → (t.card:ℝ) ≤ V) :
    (s.card:ℝ) ≤ w.Y^2*w.x^38*w.L^2*V := by
  refine FreeNumerator.count_fibers_le Prod.fst (fun z hz => mem_retained.mpr (h z hz).1.first)
    (retained_card w) hv ?_
  intro a ha
  let t := s.filter (fun z => z.1 = a)
  have he (z : Duo) (hz : z ∈ t) := (mem_filter.mp hz).2
  rw [← card_image_of_injOn (s := t) (f := Prod.snd)
    (fun i hi j hj hh => Prod.ext ((he i hi).trans (he j hj).symm) hh)]
  refine h' a (mem_retained.mp ha) _ ?_
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  rw [← he z hz,Prod.mk.eta]
  exact h z (mem_filter.mp hz).1

theorem Good.prime_second_bound (h : Good w e) :
    |((e.1.p*e.2.m:ℤ):ℝ)| ≤ w.Y^256 := by
  rw [Int.cast_mul,abs_of_pos (mul_pos (w.Lpos.trans h.left.psize.1)
    (w.lower_pos.trans h.right.msize.1)),mul_comm]
  have hx := w.xp
  have hy := w.yp
  exact (mul_le_mul (Setting.high w.mRange h.right.m) h.left.psize.2
    (w.Lpos.trans h.left.psize.1).le (by positivity)).trans (le_trans (le_of_eq (by ring)) w.within)

theorem Twice.dependent (h : Twice w (e,y)) (hd : skew (e,y) = 0) : y.1.p ∣ e.1.p*e.2.m := by
  have hh : ratio e*y.1.p*y.2.m = ratio y*e.1.p*e.2.m := sub_eq_zero.mp hd
  rw [mul_assoc (ratio y)] at hh
  exact (h.last.left.prime.dvd_or_dvd (show y.1.p ∣ ratio y*(e.1.p*e.2.m) by
    rw [← hh];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).resolve_left h.last.coprime_prime

theorem count_dependent (h : ∀ i ∈ s, Twice w i ∧ skew i = 0) :
    (s.card:ℝ) ≤ w.Y^2*w.x^64*w.L^2 := by
  have hx := w.xp
  refine (count_last (V := w.x^26) (by positivity) (fun z => skew z = 0) h ?_).trans_eq (by ring)
  intro a ha t ht
  have hp := ways_dvd w (fun z : Link => z.1.p)
    (mul_ne_zero ha.left.ppos.ne' ha.right.mpos.ne') ha.prime_second_bound
    (s := t) (fun i hi => (ht i hi).1.dependent (ht i hi).2)
  refine (price ht hp (V := w.x^24) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr
  exact count_shape hb.1.last.toLinked hb.1.last.diff fun i hi =>
    ⟨(hr i hi).1.1.last.toLinked,Prod.ext ((hr i hi).1.1.eq.symm.trans hb.1.eq) (hr i hi).2⟩

end Amplification

end
end
end Complements
