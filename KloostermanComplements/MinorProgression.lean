module

public import KloostermanComplements.DependentRows
public import KloostermanComplements.GcdGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing and reconstruction at a fixed value of the minor -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link} {e y j : Link}

theorem minor_step (hy : Twice w (e,y)) (hj : Twice w (e,j))
    (h : minor w (e,y) = minor w (e,j)) :
    e.1.m*(ratio y-ratio j) = ratio e*(y.1.m-j.1.m) := by
  have he := hy.recover_q
  rw [h] at he
  have ht := mul_left_cancel₀ w.ne (he.symm.trans hj.recover_q)
  dsimp only at ht
  linarith

theorem next_prime (hy : Twice w (e,y)) (hj : Twice w (e,j))
    (hr : ratio y = ratio j) (hn : y.1.n = j.1.n) : y.1.p = j.1.p := by
  have he := hy.last.identity
  change ratio y*y.1.n = y.1.q*y.1.p-y.2.q*y.2.p at he
  have hh : y.1.q = j.1.q := hy.q.symm.trans hj.q
  have hQ : y.2.q = j.2.q := hy.Q.symm.trans hj.Q
  have hl : y.2.p = j.2.p := hy.ell.symm.trans hj.ell
  rw [hr,hn,hh,hQ,hl] at he
  exact mul_left_cancel₀ hj.last.left.qpos.ne' (sub_left_inj.mp (he.symm.trans hj.last.identity))

theorem count_endpoint (hy : Twice w (e,y))
    (h : ∀ i ∈ s, Twice w (e,i) ∧ minor w (e,i) = minor w (e,y) ∧ ratio i = ratio y) :
    (s.card:ℝ) ≤ w.x^22 := by
  have hx := w.xp
  have hm (i : Link) (hi : i ∈ s) : i.1.m = y.1.m := by
    obtain ⟨hi,hd,hr⟩ := h i hi
    have hu := minor_step hi hy hd
    rw [hr,sub_self,mul_zero] at hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_left hy.first.rnz)
  have hn := ways_n w Prod.fst hy.last.left.qsize.1 (s := s) (m := y.1.m)
    fun i hi => ⟨(h i hi).1.last.left,(h i hi).1.q.symm.trans hy.q,hm i hi⟩
  refine (price h hn (V := w.x^11) (by positivity) ?_).trans_eq (by ring)
  intro a ha t ht
  have hu := ways_m w Prod.snd ha.1.last.right.qsize.1 (s := t) (n := a.1.n)
    fun i hi => ⟨(ht i hi).1.1.last.right,(ht i hi).1.1.Q.symm.trans ha.1.Q,
      (ht i hi).1.1.last.common.symm.trans (ht i hi).2⟩
  apply hu.finish
  intro i hi j hj hh
  obtain ⟨⟨ai,hdi,hri⟩,hni⟩ := ht i hi
  obtain ⟨⟨aj,hdj,hrj⟩,hnj⟩ := ht j hj
  have hrr := hri.trans hrj.symm
  have hnn := hni.trans hnj.symm
  refine link_ext ai.last.toLinked aj.last.toLinked
    (Prod.ext (ai.eq.symm.trans aj.eq) (next_prime ai aj hrr hnn)) hnn ?_ hh
  have he := minor_step ai aj (hdi.trans hdj.symm)
  rw [hrr,sub_self,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hy.first.rnz)

theorem ways_next_ratio (hy : Twice w (e,y))
    (h : ∀ i ∈ s, Twice w (e,i) ∧ minor w (e,i) = minor w (e,y)) :
    Ways s ratio (w.x^12*w.H^2) := by
  have hx := w.xp
  have hh := w.Hpos
  have hr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 11) w.xone)
    (one_le_pow₀ (n := 2) w.HL)
  refine (separated ratio (div_pos w.Lpos (pow_pos w.Hpos 2)) hr ?_ ?_).mono ?_
  · exact fun i hi => (h i hi).1.last.ratio_size.trans_eq (by field_simp)
  · intro i hi j hj hn
    obtain ⟨ai,hdi⟩ := h i hi
    obtain ⟨aj,hdj⟩ := h j hj
    exact ratio_gap hy.first hn ⟨_,minor_step ai aj (hdi.trans hdj.symm)⟩
  · exact (mul_le_mul_of_nonneg_right (show 6 ≤ w.x by linarith [w.big])
      (by positivity)).trans_eq (by ring)

end Amplification

end
end
end Complements
