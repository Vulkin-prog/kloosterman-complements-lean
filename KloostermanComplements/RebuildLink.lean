module

public import KloostermanComplements.ReadBack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The periodic tests recover exactly a retained link -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def relink (e : Link) (q Q m n t : ℤ) : Link := (⟨q,n,m,e.1.p⟩,⟨Q,n,t,e.2.p⟩)

structure Transfer (w : Setting) (e : Link) (R q Q m b n t : ℤ) : Prop where
  modulus : TestMod w.a e.2.p (mark w e) R
  eqs : Equations w.a e.2.p q Q m b n t (mark w e)
  cq : e.1.q ≡ q [ZMOD R]
  cQ : e.2.q ≡ Q [ZMOD R]
  cm : e.1.m ≡ m [ZMOD R]
  cb : companion w e ≡ b [ZMOD R]
  ct : e.2.m ≡ t [ZMOD R]
  qb : q ∈ dyad w.Q
  Qb : Q ∈ dyad w.Q
  mb : m ∈ dyad w.M
  nb : n ∈ dyad w.N
  tb : t ∈ dyad w.M

variable {w : Setting} {e : Link} {R q Q m b n t : ℤ}

namespace Transfer
variable (h : Transfer w e R q Q m b n t) (he : Good w e)
include h

theorem product : productDiff (relink e q Q m n t) = ratio e*n := h.eqs.diff.symm

theorem ratio_eq : ratio (relink e q Q m n t) = ratio e := by
  rw [ratio,h.product]
  exact Int.mul_ediv_cancel _ (w.positive w.nRange h.nb).ne'

include he

theorem left_rel : q ∣ m*n-w.a := by
  have ht := (h.cm.mul_left e.1.p).sub h.cb
  have hd := (Int.ModEq.of_dvd h.modulus.single ht).dvd_iff.mp
    (Linked.eliminates (w := w) (e := e))
  exact (left_test (w.positive w.qRange h.qb).ne' he.rnz h.eqs.diff h.eqs.column).mpr hd

theorem right_rel : Q ∣ t*n-w.a := by
  have ht := (h.cq.mul_right (offset w e)).add ((h.cm.sub h.ct).mul_left (ratio e*e.2.p))
  have hd := (Int.ModEq.of_dvd h.modulus.square ht).dvd_iff.mp he.final_test
  exact (right_test (w.positive w.qRange h.Qb).ne' he.rnz
    h.eqs.diff h.eqs.column h.eqs.offset).mpr hd

theorem link : Linked w (relink e q Q m n t) := by
  refine ⟨⟨h.qb,h.nb,h.mb,he.left.p,coprime_shift
    (Int.ModEq.of_dvd h.modulus.fixed h.cq) he.left.cop,h.left_rel he⟩,
    ⟨h.Qb,h.nb,h.tb,he.right.p,coprime_shift
    (Int.ModEq.of_dvd h.modulus.fixed h.cQ) he.right.cop,h.right_rel he⟩,rfl,?_⟩
  rw [h.product]
  exact dvd_mul_left _ _

theorem good : Good w (relink e q Q m n t) := by
  refine ⟨h.link he,?_,he.distinct,?_,?_,?_,?_⟩
  · rw [h.product]
    exact mul_ne_zero he.rnz (w.positive w.nRange h.nb).ne'
  · exact fun hd => he.left_prime ((Int.ModEq.of_dvd h.modulus.aux h.cQ).dvd_iff.mpr hd)
  · exact fun hd => he.right_prime ((Int.ModEq.of_dvd h.modulus.common h.cq).dvd_iff.mpr hd)
  · rw [h.ratio_eq];exact he.long
  · rw [h.ratio_eq]
    change (m.gcd (ratio e):ℝ) ≤ w.H
    have hg : e.1.m.gcd (ratio e) = m.gcd (ratio e) :=
      gcd_shift (Int.ModEq.of_dvd h.modulus.single h.cm)
    rw [← hg];exact he.reduced

theorem companion_eq : companion w (relink e q Q m n t) = b := by
  rw [companion,h.ratio_eq]
  exact unique_second (w.positive w.qRange h.qb).ne' h.eqs.diff (h.left_rel he) h.eqs.column

theorem mark_eq : mark w (relink e q Q m n t) = mark w e := by
  refine RowTag.ext rfl h.ratio_eq ?_
  change offset w (relink e q Q m n t) = offset w e
  rw [offset,h.ratio_eq,h.companion_eq he]
  exact unique_slope (w.positive w.qRange h.Qb).ne' h.eqs.offset

end Transfer

end Amplification

end
end
end Complements
