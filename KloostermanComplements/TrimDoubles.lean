module

public import KloostermanComplements.MinorProgression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding all deletions after the second square -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Duo}

theorem count_short_minor (h : ∀ i ∈ s, Twice w i ∧ |(minor w i:ℝ)| ≤ w.L/w.H^4) :
    (s.card:ℝ) ≤ w.Y^2*w.L^3/w.x^107 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := w.Hpos
  have hu : 1 ≤ w.L/w.H^4 := by
    rw [one_le_div (pow_pos hh _),Setting.H,Setting.L,← pow_mul]
    exact w.mono (by decide)
  refine (count_last (V := (3*(w.L/w.H^4))*(w.x^12*w.H^2*w.x^22))
    (by positivity) (fun i => |(minor w i:ℝ)| ≤ w.L/w.H^4) h ?_).trans ?_
  · intro a _ t ht
    have hd := ways (fun y : Link => minor w (a,y)) (axis_size hu) (s := t)
      fun i hi => mem_axis.mpr (ht i hi).2
    refine price ht hd (by positivity) ?_
    intro b hb r hr
    have hi (i : Link) (h : i ∈ r) := And.intro (hr i h).1.1 (hr i h).2
    refine price hi (ways_next_ratio hb.1 hi) (by positivity) ?_
    intro c hc u hc'
    exact count_endpoint hc.1 fun j hj => ⟨(hc' j hj).1.1,
      (hc' j hj).1.2.trans hc.2.symm,(hc' j hj).2⟩
  · have h3 : 3 ≤ w.x := by linarith [w.big]
    calc
      _ ≤ w.Y^2*w.x^38*w.L^2*(w.x*(w.L/w.H^4)*(w.x^12*w.H^2*w.x^22)) := by gcongr
      _ = _ := by unfold Setting.H;field_simp

theorem double_loss (w : Setting) :
    (((doubles w \ selected w).card):ℝ) ≤ w.Y^2*w.L^3/w.x^106 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hu (z : Duo) (hz : z ∈ doubles w \ selected w) : Twice w z ∧ ¬ strong w z := by
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    exact ⟨mem_doubles.mp hz,fun h => hn (mem_filter.mpr ⟨hz,h⟩)⟩
  have he := FreeNumerator.count_or (s := doubles w \ selected w) (fun z => skew z = 0)
    (count_dependent (w := w) fun z hz => ⟨(hu _ (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    (count_short_minor (w := w) fun z hz => by
      obtain ⟨hz,hn⟩ := mem_filter.mp hz
      exact ⟨(hu _ hz).1,le_of_not_gt fun h => (hu _ hz).2 ⟨h,hn⟩⟩)
  have hc : w.Y^2*w.x^64*w.L^2 ≤ w.Y^2*w.L^3/w.x^107 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = w.Y^2*w.L^2*w.x^171 := by ring
      _ ≤ w.Y^2*w.L^2*w.L := mul_le_mul_of_nonneg_left (w.mono (by decide)) (by positivity)
      _ = _ := by ring
  refine he.trans ((add_le_add hc le_rfl).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right w.two (by positivity)).trans_eq (by field_simp)

def V (w : Setting) (F : ℤ → ℂ) := ∑ z ∈ selected w, doubled (signalB F) z

theorem square_two (w : Setting) (F γ : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) (hg : ∀ q, ‖γ q‖ ≤ 1) :
    ‖W w F γ‖^2 ≤ w.Y^2*w.x^13*w.L*(w.Y^2*w.L^3/w.x^106 + ‖V w F‖) := by
  have hx := w.xp
  have hl := w.Lpos
  refine (second_square w F γ hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hh (e : Link) : ‖signalB F e‖ ≤ 1 := norm_pair (hf _) (hf _)
  exact trim (filter_subset _ _) _ (fun _ _ => norm_pair (hh _) (hh _)) (double_loss w)

end Amplification

end
end
end Complements
