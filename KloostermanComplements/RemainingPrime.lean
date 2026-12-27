module

public import KloostermanComplements.Shapes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixing the ratio determines the first prime modulo the second -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link} {e y : Link}

structure Over (w : Setting) (e y : Link) : Prop extends Linked w y where
  q : y.1.q = e.1.q
  m : y.1.m = e.1.m
  n : y.1.n = e.1.n
  ell : y.2.p = e.2.p
  r : ratio y = ratio e

theorem Over.eq (h : Over w e y) :
    ratio e*e.1.n = e.1.q*y.1.p-y.2.q*e.2.p := by
  simpa only [h.q,h.n,h.ell,h.r] using h.identity

theorem ways_prime (he : Linked w e) (ha : apart e)
    (h : ∀ i ∈ s, Over w e i) :
    Ways s (fun z => z.1.p) w.x := by
  refine (separated _ w.Lpos (R := 64) (by norm_num) ?_ ?_).mono (by linarith [w.big])
  · intro i hi
    have hu := (h i hi).left
    rw [abs_of_pos (by exact_mod_cast hu.ppos)]
    exact hu.psize.2
  · intro i hi j hj hn
    have hc := he.right.prime.coprime_iff_not_dvd.mpr ha.2.2.2
    have hd : e.2.p ∣ i.1.p-j.1.p := by
      apply hc.dvd_of_dvd_mul_left
      refine ⟨i.2.q-j.2.q,?_⟩
      linarith [(h i hi).eq,(h j hj).eq]
    exact (he.right.psize.1.le.trans (le_abs_self _)).trans (gap_of_dvd hn hd)

theorem count_over (he : Linked w e) (ha : apart e) (h : ∀ i ∈ s, Over w e i) :
    (s.card:ℝ) ≤ w.x^12 := by
  have hx := w.xp
  refine (price h (ways_prime he ha h) (V := w.x^11) (by positivity) ?_).trans_eq (by ring)
  intro a ha t ht
  have hQ (i : Link) (hi : i ∈ t) : i.2.q = a.2.q := by
    have heq : i.1.p = a.1.p := (ht i hi).2
    have hj := (ht i hi).1.eq
    rw [heq] at hj
    exact mul_right_cancel₀ he.right.ppos.ne' (by linarith [ha.eq])
  have hu := ways_m w Prod.snd ha.right.qsize.1 (s := t) (n := e.1.n)
    fun i hi => ⟨(ht i hi).1.right,hQ i hi,(ht i hi).1.common.symm.trans (ht i hi).1.n⟩
  apply hu.finish
  intro i hi j hj heq
  obtain ⟨ai,hpi⟩ := ht i hi
  obtain ⟨aj,hpj⟩ := ht j hj
  exact link_ext ai.toLinked aj.toLinked
    (Prod.ext (Prod.ext (ai.q.trans aj.q.symm)
      (Prod.ext ((hQ i hi).trans (hQ j hj).symm) (ai.ell.trans aj.ell.symm)))
        (hpi.trans hpj.symm))
    (ai.n.trans aj.n.symm) (ai.m.trans aj.m.symm) heq

end Amplification

end
end
end Complements
