module

public import KloostermanComplements.Clashes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit deduction of the balanced estimate from the nonparallel sum -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {F γ ξ : ℤ → ℂ}

theorem V_bound (hf : ∀ m, ‖F m‖ ≤ 1) (hm : ‖main w F‖ ≤ w.Y^2*w.L^3*w.x^737) :
    ‖V w F‖ ≤ w.Y^2*w.L^3/w.x^125 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hu : ‖U w F‖ ≤ w.Y^2*w.L^3*w.x^738 := by
    refine (third_loss w F hf).trans ((add_le_add le_rfl hm).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right w.two (by positivity)).trans_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  refine (square_three w F hf).trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  rw [div_pow,eq_div_iff (by positivity)]
  unfold Setting.L
  ring

theorem W_bound (hf : ∀ m, ‖F m‖ ≤ 1) (hg : ∀ q, ‖γ q‖ ≤ 1)
    (hv : ‖V w F‖ ≤ w.Y^2*w.L^3/w.x^125) :
    ‖W w F γ‖ ≤ w.Y^2*w.L^2/w.x^46 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hh := hv.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hx _)
    (w.mono (by decide : 106 ≤ 125)))
  apply le_of_sq_le_sq _ (by positivity)
  refine (square_two w F γ hf hg).trans ?_
  have he := (add_le_add le_rfl hh : w.Y^2*w.L^3/w.x^106 + ‖V w F‖ ≤ _)
  rw [← two_mul] at he
  have ht := he.trans (mul_le_mul_of_nonneg_right w.two (by positivity))
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by field_simp)

theorem from_three (w : Setting) (F ξ : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1)
    (hi : ∀ n, ‖ξ n‖ ≤ 1) (hm : ‖main w F‖ ≤ w.Y^2*w.L^3*w.x^737) :
    raw w.M w.N w.Q w.a F ξ ≤ w.Y^2/w.x^11 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  obtain ⟨γ,hg,he⟩ := square_one w F ξ hf hi
  have hw := W_bound hf hg (V_bound hf hm)
  have hh := hw.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hx _)
    (w.mono (by decide : 38 ≤ 46)))
  have ht := (add_le_add le_rfl hh : w.Y^2*w.L^2/w.x^38 + ‖W w F γ‖ ≤ _)
  rw [← two_mul] at ht
  have hb : (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ) ≤
      w.L/w.x*(w.Y^2/w.x^11) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hu := ht.trans (mul_le_mul_of_nonneg_right w.two (by positivity))
    exact he.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by field_simp))
  have hc : w.L/w.x ≤ (w.pool.card:ℝ) := (div_le_iff₀ hx).mpr w.pool_enough
  exact le_of_mul_le_mul_left (hb.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    ((div_pos hl hx).trans_le hc)

end Amplification

end
end
end Complements
