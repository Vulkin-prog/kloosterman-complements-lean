module

public import KloostermanComplements.BadRatios
public import KloostermanComplements.Coincidences
public import KloostermanComplements.RemainingPrime
public import KloostermanComplements.AmplifiedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling all the terms deleted before the second square -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Link}

theorem count_irregular (h : ∀ i ∈ s, Linked w i ∧ apart i ∧ ¬ regular w i) :
    (s.card:ℝ) ≤ w.Y^2*w.x^51*w.L^2/w.H := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := w.Hpos
  have hq := ways_box (fun z : Link => z.1.q) w.qRange (s := s) fun i hi => (h i hi).1.left.q
  have hm := ways_box (fun z : Link => z.1.m) w.mRange (s := s) fun i hi => (h i hi).1.left.m
  have hp := ways_pool (fun z : Link => z.2.p) (s := s) (w := w) fun i hi => (h i hi).1.right.p
  refine (price h (hq.pair (hm.pair hp)) (V := w.x^38*(w.L/w.H))
    (by positivity) ?_).trans_eq (by unfold Setting.upper;ring)
  intro a ha t ht
  simp only [Prod.mk.injEq] at ht
  have hn := ways_n w Prod.fst ha.1.left.qsize.1 (s := t) (m := a.1.m)
    fun i hi => ⟨(ht i hi).1.1.left,(ht i hi).2.1,(ht i hi).2.2.1⟩
  have hr := ways_bad_ratio ha.1.left.m (s := t)
    fun i hi => ⟨(ht i hi).1.1,(ht i hi).2.2.1,(ht i hi).1.2.2⟩
  refine (price ht (hn.pair hr) (V := w.x^12) (by positivity) ?_).trans_eq (by ring)
  intro b hb r hr'
  refine count_over hb.1.1 hb.1.2.1 ?_
  intro i hi
  obtain ⟨⟨⟨hi,_⟩,hq,hm,hl'⟩,he⟩ := hr' i hi
  exact ⟨hi,hq.trans hb.2.1.symm,hm.trans hb.2.2.1.symm,(Prod.mk.inj he).1,
    hl'.trans hb.2.2.2.symm,(Prod.mk.inj he).2⟩

theorem link_loss (w : Setting) :
    (((links w \ retained w).card):ℝ) ≤ w.Y^2*w.L^2/w.x^38 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := w.Hpos
  have hb (i : Link) (hi : i ∈ links w \ retained w) :
      Linked w i ∧ ¬ (apart i ∧ regular w i) := by
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact ⟨mem_links.mp hi,fun he => hj (mem_filter.mpr ⟨hi,he⟩)⟩
  have he := FreeNumerator.count_or (s := links w \ retained w) apart
    (count_irregular (w := w) (fun i hi => by
      obtain ⟨hi,ha⟩ := mem_filter.mp hi
      exact ⟨(hb i hi).1,ha,fun hr => (hb i hi).2 ⟨ha,hr⟩⟩))
    (count_touch (w := w) fun i hi =>
      ⟨(hb i (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  have hc : w.Y^2*w.x^40*w.L ≤ w.Y^2*w.x^51*w.L^2/w.H := by
    rw [le_div_iff₀ hh]
    calc
      _ = w.Y^2*w.x^40*(w.L*w.H) := by ring
      _ ≤ w.Y^2*w.x^51*(w.L*w.L) := by
        have h1 := w.Hle
        have h2 := w.mono (by decide : 40 ≤ 51)
        gcongr
      _ = _ := by ring
  refine he.trans ((add_le_add le_rfl hc).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right w.two (by positivity)).trans_eq (by unfold Setting.H;field_simp)

theorem norm_pair {z y : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖z*conj y‖ ≤ 1 := by
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_mul hz hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def W (w : Setting) (F γ : ℤ → ℂ) := ∑ e ∈ retained w, doubled (signalA F γ) e

theorem square_one (w : Setting) (F ξ : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) (hx : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
      (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ)^2 ≤
        w.Y^2*w.x^13*(w.Y^2*w.L^2/w.x^38 + ‖W w F γ‖) := by
  obtain ⟨γ,hg,he⟩ := first_square w F ξ hx
  refine ⟨γ,hg,he.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sq_nonneg _) (pow_nonneg w.xp.le _)))⟩
  have hh (a : Atom) : ‖signalA F γ a‖ ≤ 1 := by
    rw [signalA,norm_mul]
    exact (mul_le_mul (hg _) (hf _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact trim (filter_subset _ _) _ (fun _ _ => norm_pair (hh _) (hh _)) (link_loss w)

end Amplification

end
end
end Complements
