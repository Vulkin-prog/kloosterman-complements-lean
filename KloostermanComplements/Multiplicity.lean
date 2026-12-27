module

public import KloostermanComplements.Pinned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting representations with one prime constrained by a divisor -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {a : Duo} {s : Finset Duo}

theorem count_two_ratios (ha : Selected w a)
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p = a.1.1.p ∧ ratio i.1 = ratio a.1 ∧ ratio i.2 = ratio a.2) :
    (s.card:ℝ) ≤ w.x^25*w.H^2 := by
  have hx := w.xp
  have he := ways_common_prime ha (s := s) fun i hi => ⟨(h i hi).1,(h i hi).2.2⟩
  have hp := ways_last_prime (s := s) (w := w) (a := a) (r := ratio a.2)
    fun i hi => ⟨(h i hi).1,(h i hi).2.2.2⟩
  refine (price h (he.pair hp) (V := w.x^22) (by positivity) ?_).trans_eq (by ring)
  intro z hz t ht
  refine count_pinned hz.1.mem ?_
  intro i hi
  obtain ⟨⟨hi,hp,hr,hr'⟩,he⟩ := ht i hi
  exact ⟨hi.transfer hz.1,hz.1.mem,hr.trans hz.2.2.1.symm,hr'.trans hz.2.2.2.symm,
    hp.trans hz.2.1.symm,(Prod.mk.inj he).2,(Prod.mk.inj he).1⟩

theorem count_first_ratio {p r : ℤ}
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p = p ∧ ratio i.1 = r) :
    (s.card:ℝ) ≤ w.x^39*w.H^7 := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := ways_last_ratio (s := s) (w := w) (a := a) (r := r)
    fun i hi => ⟨(h i hi).1,(h i hi).2.2⟩
  refine (price h hr (V := w.x^25*w.H^2) (by positivity) ?_).trans_eq (by ring)
  intro z hz t ht
  refine count_two_ratios hz.1.mem ?_
  intro i hi
  obtain ⟨⟨hi,hp,hr⟩,hr'⟩ := ht i hi
  exact ⟨hi.transfer hz.1,hp.trans hz.2.1.symm,hr.trans hz.2.2.symm,hr'⟩

theorem count_first_prime (ha : Selected w a)
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p = a.1.1.p) :
    (s.card:ℝ) ≤ w.x^41*w.H^7 := by
  have hx := w.xp
  have hh := w.Hpos
  have hc := (ha.first.left.cap_p.over.mul ha.first.left.cap_m).weaken
    w.yone (by decide : 1+2 ≤ 4)
  have he := (hc.sub ha.first.cap_b w.Ytwo).final (by decide)
  have hr := ways_dvd w (fun z : Duo => ratio z.1) ha.first.not_equal he
    (s := s) fun i hi => (h i hi).1.gap (h i hi).2
  refine (price h hr (V := w.x^39*w.H^7) (by positivity) ?_).trans_eq (by ring)
  intro z _ t ht
  exact count_first_ratio (a := a) (p := a.1.1.p) (r := ratio z.1)
    fun i hi => ⟨(ht i hi).1.1,(ht i hi).1.2,(ht i hi).2⟩

theorem count_factor {u : ℤ} (hu : u ≠ 0) (hh : |(u:ℝ)| ≤ w.Y^256)
    (h : ∀ i ∈ s, Same w a i ∧ i.1.1.p ∣ u) :
    (s.card:ℝ) ≤ w.x^43*w.H^7 := by
  have hx := w.xp
  have hp := w.Hpos
  have he := ways_dvd w (fun z : Duo => z.1.1.p) hu hh (s := s) fun i hi => (h i hi).2
  refine (price h he (V := w.x^41*w.H^7) (by positivity) ?_).trans_eq (by ring)
  intro z hz t ht
  exact count_first_prime hz.1.mem fun i hi =>
    ⟨(ht i hi).1.1.transfer hz.1,(ht i hi).2⟩

end Amplification

end
end
end Complements
