module

public import KloostermanComplements.FinalPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering both links up to the two final arguments -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Pinned (w : Setting) (a z : Duo) : Prop extends Same w a z where
  base : Selected w a
  r : ratio z.1 = ratio a.1
  r' : ratio z.2 = ratio a.2
  p : z.1.1.p = a.1.1.p
  p' : z.2.1.p = a.2.1.p
  l : z.1.2.p = a.1.2.p

variable {w : Setting} {a z y : Duo} {s : Finset Duo}

namespace Pinned
variable (h : Pinned w a z)
include h

theorem swap : Pinned w a.swap z.swap :=
  ⟨h.toSame.swap,h.base.swap,h.r',h.r,h.p',h.p,h.mem.ell.symm.trans (h.l.trans h.base.ell)⟩

theorem transfer (hy : Pinned w a y) : Pinned w y z :=
  ⟨h.toSame.transfer hy.toSame,hy.mem,h.r.trans hy.r.symm,h.r'.trans hy.r'.symm,
    h.p.trans hy.p.symm,h.p'.trans hy.p'.symm,h.l.trans hy.l.symm⟩

theorem q : z.1.1.q = a.1.1.q := h.raw_q h.base h.r h.r'

theorem Q : z.1.2.q = a.1.2.q := by
  have he := h.raw_product h.base h.r h.r'
  rw [h.l] at he
  exact mul_left_cancel₀ h.base.first.right.ppos.ne' he

theorem n : z.1.1.n = a.1.1.n := by
  have he := h.mem.first.identity
  rw [h.q,h.Q,h.l,h.p,h.r] at he
  exact mul_left_cancel₀ h.base.first.rnz (he.trans h.base.first.identity.symm)

theorem link (ht : z.1.2.m = a.1.2.m) : z.1 = a.1 :=
  link_ext h.mem.first.toLinked h.base.first.toLinked
    (Prod.ext (Prod.ext h.q (Prod.ext h.Q h.l)) h.p) h.n h.m ht

theorem link_offset (hk : offset w z.1 = offset w a.1) : z.1 = a.1 := by
  have he := h.mem.first.offset_identity
  rw [h.p,h.Q,h.one,h.r,hk,← h.base.first.offset_identity] at he
  exact h.link (mul_left_cancel₀ h.base.first.left.ppos.ne'
    (sub_left_inj.mp (mul_left_cancel₀ h.base.first.rnz he)))

end Pinned

theorem tag_unique (hz : Selected w z) (hy : Selected w y) (he : matrix w y = matrix w z)
    (ht : tag w y = tag w z) : y = z := by
  simp only [tag,mark,Tag.mk.injEq,RowTag.mk.injEq] at ht
  obtain ⟨hl,⟨hp,hr,hk⟩,hp',hr',hk'⟩ := ht
  have h : Pinned w z y := ⟨⟨hy,he⟩,hz,hr,hr',hp,hp',hl⟩
  exact Prod.ext (h.link_offset hk) (h.swap.link_offset hk')

theorem ways_end (ha : Selected w a) (h : ∀ i ∈ s, Pinned w a i) :
    Ways s (fun i => i.1.2.m) (w.x^11) :=
  ways_m w (fun z : Duo => z.1.2) ha.first.right.qsize.1 (n := a.1.1.n) fun i hi =>
    ⟨(h i hi).mem.first.right,(h i hi).Q,(h i hi).mem.first.common.symm.trans (h i hi).n⟩

theorem count_pinned (ha : Selected w a) (h : ∀ i ∈ s, Pinned w a i) :
    (s.card:ℝ) ≤ w.x^22 := by
  have hm := ways_m w (fun z : Duo => z.2.2) ha.last.right.qsize.1
    (n := a.2.1.n) (s := s) fun i hi =>
    ⟨(h i hi).mem.last.right,(h i hi).swap.Q,(h i hi).mem.last.common.symm.trans (h i hi).swap.n⟩
  refine (((ways_end ha h).pair hm).finish ?_).trans_eq (by ring)
  intro i hi j hj he
  have hh := (h i hi).transfer (h j hj)
  exact Prod.ext (hh.link (Prod.mk.inj he).1) (hh.swap.link (Prod.mk.inj he).2)

end Amplification

end
end
end Complements
