module

public import KloostermanComplements.Gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Links with a prescribed pair of moduli and primes -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {e y : Link} {s : Finset Link}

def fixed (e : Link) := (e.1.q,e.2.q,e.2.p)
def shape (e : Link) := (fixed e,e.1.p)

theorem shape_eq (h : shape y = shape e) :
    y.1.q = e.1.q ∧ y.2.q = e.2.q ∧ y.2.p = e.2.p ∧ y.1.p = e.1.p := by
  simp only [shape,fixed,Prod.mk.injEq] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩

theorem same_diff (h : shape y = shape e) : productDiff y = productDiff e := by
  obtain ⟨hq,hQ,hℓ,hp⟩ := shape_eq h
  rw [productDiff,productDiff,hq,hQ,hℓ,hp]

theorem link_ext (hy : Linked w y) (he : Linked w e)
    (hu : shape y = shape e) (hn : y.1.n = e.1.n) (hm : y.1.m = e.1.m)
    (ht : y.2.m = e.2.m) : y = e := by
  obtain ⟨hq,hQ,hℓ,hp⟩ := shape_eq hu
  exact Prod.ext (Atom.ext hq hn hm hp) (Atom.ext hQ (hy.common.symm.trans (hn.trans he.common)) ht hℓ)

theorem count_ms (he : Linked w e)
    (h : ∀ i ∈ s, Linked w i ∧ shape i = shape e ∧ i.1.n = e.1.n) :
    (s.card:ℝ) ≤ w.x^22 := by
  have hm := ways_m w Prod.fst he.left.qsize.1 (n := e.1.n) (s := s)
    (fun i hi => ⟨(h i hi).1.left,(shape_eq (h i hi).2.1).1,(h i hi).2.2⟩)
  have ht := ways_m w Prod.snd he.right.qsize.1 (n := e.1.n) (s := s)
    (fun i hi => ⟨(h i hi).1.right,(shape_eq (h i hi).2.1).2.1,
      (h i hi).1.common.symm.trans (h i hi).2.2⟩)
  refine (Ways.finish (hm.pair ht) ?_).trans_eq (by ring)
  intro i hi j hj hh
  exact link_ext (h i hi).1 (h j hj).1 ((h i hi).2.1.trans (h j hj).2.1.symm)
    ((h i hi).2.2.trans (h j hj).2.2.symm) (Prod.mk.inj hh).1 (Prod.mk.inj hh).2

theorem Setting.within (w : Setting) : 128*w.Y*w.x^5*w.L ≤ w.Y^256 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  calc
    _ ≤ w.Y*w.Y*w.Y*w.Y := by
      gcongr
      · exact le_trans (by linarith [w.big]) w.xy
      · exact w.fits (by decide)
      · exact w.Lle
    _ = w.Y^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ w.yone (by decide)

theorem Admits.prod_size {a : Atom} (h : Admits w a) :
    |((a.q*a.p:ℤ):ℝ)| ≤ w.Y^256 := by
  rw [Int.cast_mul,abs_of_pos h.prod_bound.1]
  exact h.prod_bound.2.trans w.within

theorem count_shape (he : Linked w e) (hd : productDiff e ≠ 0)
    (h : ∀ i ∈ s, Linked w i ∧ shape i = shape e) :
    (s.card:ℝ) ≤ w.x^24 := by
  have hx := w.xp
  have hn := ways_dvd w (fun z : Link => z.1.n) hd (he.diff_size.trans w.within)
    (s := s) (fun i hi => by rw [← same_diff (h i hi).2];exact (h i hi).1.congr)
  refine (price h hn (V := w.x^22) (by positivity) ?_).trans_eq (by ring)
  intro i hi t ht
  exact count_ms hi.1 fun j hj => ⟨(ht j hj).1.1,(ht j hj).1.2.trans hi.2.symm,(ht j hj).2⟩

theorem count_fixed (e : Link)
    (h : ∀ i ∈ s, (Linked w i ∧ productDiff i ≠ 0) ∧ fixed i = fixed e) :
    (s.card:ℝ) ≤ w.x^25*w.L := by
  have hx := w.xp
  have hp := ways_pool (fun z : Link => z.1.p) (w := w) (s := s)
    (fun i hi => (h i hi).1.1.left.p)
  refine (price h hp (V := w.x^24) (by positivity) ?_).trans_eq (by ring)
  intro i hi t ht
  exact count_shape hi.1.1 hi.1.2 fun j hj =>
    ⟨(ht j hj).1.1.1,Prod.ext ((ht j hj).1.2.trans hi.2.symm) (ht j hj).2⟩

theorem ways_fixed (h : ∀ i ∈ s, Linked w i) :
    Ways s fixed (w.Y^2*w.x^13*w.L) := by
  have hq := ways_box (fun z : Link => z.1.q) w.qRange (s := s) fun i hi => (h i hi).left.q
  have hQ := ways_box (fun z : Link => z.2.q) w.qRange (s := s) fun i hi => (h i hi).right.q
  have hp := ways_pool (fun z : Link => z.2.p) (s := s) (w := w) fun i hi => (h i hi).right.p
  exact (hq.pair (hQ.pair hp)).mono (by unfold Setting.upper;exact le_of_eq (by ring))

theorem count_nonzero (h : ∀ i ∈ s, Linked w i ∧ productDiff i ≠ 0) :
    (s.card:ℝ) ≤ w.Y^2*w.x^38*w.L^2 := by
  have hx := w.xp
  have hl := w.Lpos
  have hf := ways_fixed (s := s) (w := w) fun i hi => (h i hi).1
  refine (price h hf (V := w.x^25*w.L) (by positivity) ?_).trans_eq (by ring)
  exact fun a _ _ ht => count_fixed a ht

theorem retained_card (w : Setting) : ((retained w).card:ℝ) ≤ w.Y^2*w.x^38*w.L^2 :=
  count_nonzero fun _ hi => ⟨(mem_retained.mp hi).toLinked,(mem_retained.mp hi).diff⟩

end Amplification

end
end
end Complements
