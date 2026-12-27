module

public import KloostermanComplements.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A short step and a long step on one common set of rows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

def loss (Z : ℝ) := 10^7*Z^5

structure TwoSteps (M Z : ℝ) (a : ℤ) (α : ℝ) (f : ℤ → ℝ) (t : Finset ℤ)
    (r j : ℤ) (u v : ℝ) : Prop extends Geometry M Z where
  center : a ∈ dyad M
  subset : t ⊆ dyad M
  count : M/loss Z ≤ t.card
  positive : 1 ≤ |(r:ℝ)|
  short : |(r:ℝ)| ≤ 400*Z
  long : M/(400*Z^9) ≤ |(j:ℝ)|
  upper : |(j:ℝ)| ≤ M/Z^8
  first : ∀ y ∈ t, Near (r*(f y-α)+((y:ℝ)-a)*u) (2*Z/M)
  last : ∀ y ∈ t, Near (j*(f y-α)+((y:ℝ)-a)*v) (2*Z/M)

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}
variable {r j : ℤ} {u v : ℝ}

theorem Geometry.loss_one (h : Geometry M Z) : 1 ≤ loss Z := by
  unfold loss
  linarith [one_le_pow₀ (n := 5) h.zone]

theorem Graph.two_steps (h : Graph M Z a α b f g s A) :
    ∃ t : Finset ℤ, t ⊆ s ∧ ∃ r j u v, TwoSteps M Z a α f t r j u v := by
  have hm := h.mp
  have hz := h.zp
  obtain ⟨s₀,hs,hh⟩ := h.dense
  have ha (y : ℤ) (hy : y ∈ s₀) := And.intro (h.cols _ (hh y hy).1) (hh y hy).2
  have h₀ : s₀.Nonempty :=
    card_pos.mp (by exact_mod_cast (show 0 < M/(4*Z) by positivity).trans_le hs)
  have he : 1 ≤ 4*Z := by linarith [h.zone]
  have hl : 100*(4*Z) ≤ M := h.gap.trans (div_le_self hm.le (one_le_pow₀ h.zone))
  obtain ⟨x,x',hr,hu,t,ht,hx⟩ := common_rows A h₀ ha he le_rfl hl
  have h₁ : t.Nonempty := card_pos.mp (by
    have hu := (show 0 < M/(4*Z) by positivity).trans_le hs
    exact_mod_cast (div_pos hu (show 0 < 72*(4*Z)^2 by positivity)).trans_le ht)
  obtain ⟨d,d',hj,hv,w,hw,hd⟩ := common_rows A h₁
    (fun y hy => ha y (hx y hy).1) he h.gap (div_le_self hm.le (one_le_pow₀ h.zone))
  have hi (y : ℤ) (hy : y ∈ w) := (hh y (hx y (hd y hy).1).1).1
  refine ⟨w,fun i hi' => hi i hi',x-x',d-d',g x-g x',g d-g d',
    h.toGeometry,h.centre,fun i hi' => h.rows (hi i hi'),?_,?_,?_,?_,?_,?_,?_⟩
  · have hh' := div_le_div_of_nonneg_right hs (show 0 ≤ 72*(4*Z)^2 by positivity)
    refine le_trans ?_ ((div_le_div_of_nonneg_right (hh'.trans ht) (by positivity)).trans hw)
    unfold loss
    field_simp
    norm_num
  · rw [Int.cast_sub];rwa [div_self (by positivity)] at hr
  · rw [Int.cast_sub];linarith
  · rw [Int.cast_sub]
    exact (le_of_eq (by ring)).trans hj
  · rw [Int.cast_sub];exact hv
  · intro y hy
    exact h.difference (hi y hy) (hx y (hd y hy).1).2.1 (hx y (hd y hy).1).2.2
  · intro y hy
    exact h.difference (hi y hy) (hd y hy).2.1 (hd y hy).2.2

end Rows

end
end
end Complements
