module

public import KloostermanComplements.Shapes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equal products and collisions of auxiliary primes -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link} {e y : Link}

def initial (e : Link) := (e.1.q,e.1.n,e.1.p)

theorem count_equal (h : ∀ i ∈ s, Linked w i ∧ productDiff i = 0) :
    (s.card:ℝ) ≤ w.Y^2*w.x^37*w.L := by
  have hx := w.xp
  have hq := ways_box (fun z : Link => z.1.q) w.qRange (s := s) fun i hi => (h i hi).1.left.q
  have hn := ways_box (fun z : Link => z.1.n) w.nRange (s := s) fun i hi => (h i hi).1.left.n
  have hp := ways_pool (fun z : Link => z.1.p) (s := s) (w := w) fun i hi => (h i hi).1.left.p
  have hu : Ways s initial _ := hq.pair (hn.pair hp)
  refine (price h hu (V := w.x^24) (by positivity) ?_).trans_eq (by unfold Setting.upper;ring)
  intro a ha t ht
  have aux (i : Link) (hi : i ∈ t) :
      i.1.q = a.1.q ∧ i.1.n = a.1.n ∧ i.1.p = a.1.p ∧
        i.2.q*i.2.p = a.1.q*a.1.p := by
    obtain ⟨⟨_,hd⟩,he⟩ := ht i hi
    simp only [initial,Prod.mk.injEq] at he
    exact ⟨he.1,he.2.1,he.2.2,(sub_eq_zero.mp hd).symm.trans (by rw [he.1,he.2.2])⟩
  have hQ := ways_dvd w (fun z : Link => z.2.q)
    (mul_ne_zero ha.1.left.qpos.ne' ha.1.left.ppos.ne') ha.1.left.prod_size
    (s := t) fun i hi => ⟨_,(aux i hi).2.2.2.symm⟩
  refine (price (fun i hi => And.intro (ht i hi).1.1 (aux i hi)) hQ
    (V := w.x^22) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr
  refine count_ms hb.1 ?_
  intro i hi
  obtain ⟨⟨hi,h1,h2,h3,h4⟩,he⟩ := hr i hi
  obtain ⟨hb,b1,b2,b3,b4⟩ := hb
  change i.2.q = b.2.q at he
  have hℓ := mul_left_cancel₀ hb.right.qpos.ne' (by rw [← he,h4,he,b4] :
    b.2.q*i.2.p = b.2.q*b.2.p)
  exact ⟨hi,by simp only [shape,fixed,h1,b1,he,hℓ,h3,b3],h2.trans b2.symm⟩

theorem count_collide (h : ∀ i ∈ s, (Linked w i ∧ productDiff i ≠ 0) ∧
    i.1.p ∣ i.2.q*i.2.p) : (s.card:ℝ) ≤ w.Y^2*w.x^39*w.L := by
  have hx := w.xp
  have hf := ways_fixed (s := s) (w := w) fun i hi => (h i hi).1.1
  refine (price h hf (V := w.x^26) (by positivity) ?_).trans_eq (by ring)
  intro a ha t ht
  have ha' := ha.1.1.right
  have hp := ways_dvd w (fun z : Link => z.1.p)
    (mul_ne_zero ha'.qpos.ne' ha'.ppos.ne') ha'.prod_size (s := t) fun i hi => by
      obtain ⟨⟨_,hd⟩,he⟩ := ht i hi
      simp only [fixed,Prod.mk.injEq] at he
      rwa [he.2.1,he.2.2] at hd
  refine (price ht hp (V := w.x^24) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr
  exact count_shape hb.1.1.1 hb.1.1.2 fun i hi =>
    ⟨(hr i hi).1.1.1.1,Prod.ext ((hr i hi).1.2.trans hb.2.symm) (hr i hi).2⟩

theorem Linked.symm (h : Linked w e) : Linked w e.swap := by
  refine ⟨h.right,h.left,h.common.symm,?_⟩
  have hh := h.congr
  rw [h.common] at hh
  exact dvd_sub_comm.mp hh

theorem count_touch (h : ∀ i ∈ s, Linked w i ∧ ¬ apart i) :
    (s.card:ℝ) ≤ w.Y^2*w.x^40*w.L := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have he (i : Link) (hi : i ∈ s) (hd : productDiff i ≠ 0)
      (hp : ¬ i.1.p ∣ i.2.q*i.2.p) : i.2.p ∣ i.1.q := by
    by_contra hn
    apply (h i hi).2
    exact ⟨hd,fun hh => hp (by rw [hh];exact dvd_mul_left _ _),
      fun hh => hp (dvd_mul_of_dvd_left hh _),hn⟩
  let t := s.filter (fun i => productDiff i ≠ 0)
  let C := w.Y^2*w.x^39*w.L
  have hb : (t.card:ℝ) ≤ C + C := by
    refine FreeNumerator.count_or (fun i => i.1.p ∣ i.2.q*i.2.p) ?_ ?_
    · refine count_collide ?_
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨his,hd⟩ := mem_filter.mp hi
      exact ⟨⟨(h i his).1,hd⟩,hp⟩
    · rw [← card_image_of_injective _ (Prod.swap_injective (α := Atom) (β := Atom))]
      refine count_collide ?_
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      obtain ⟨hjs,hd⟩ := mem_filter.mp hj
      exact ⟨⟨(h j hjs).1.symm,sub_ne_zero.mpr (sub_ne_zero.mp hd).symm⟩,
        dvd_mul_of_dvd_left (he j hjs hd hp) _⟩
  have ha : ((s.filter (fun i => productDiff i = 0)).card:ℝ) ≤ C := by
    refine (count_equal (w := w) ?_).trans ?_
    · exact fun i hi => ⟨(h i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    · unfold C
      gcongr <;> first | exact w.xone | norm_num
  refine (FreeNumerator.count_or (fun i => productDiff i = 0) ha hb).trans ?_
  calc
    _ = 3*C := by ring
    _ ≤ w.x*C := by unfold C;gcongr;linarith [w.big]
    _ = _ := by unfold C;ring

end Amplification

end
end
end Complements
