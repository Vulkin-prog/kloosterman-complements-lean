module

public import KloostermanComplements.TwoAxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complete rectangular differences of the inverse of a product -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rectangles
open Sampling.Cubes Sampling.Poles
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] {m j : ℕ} {ψ : AddChar K ℂ} {c : K}

/-- The product phase is set to zero on either axis. -/
def kernel (ψ : AddChar K ℂ) (c x y : K) : ℂ :=
  if x*y = 0 then 0 else ψ (c/(x*y))

theorem kernel_bound (ψ : AddChar K ℂ) (c x y : K) : ‖kernel ψ c x y‖ ≤ 1 := by
  unfold kernel
  split <;> simp [AddChar.norm_apply]

omit [Fintype K] in
theorem kernel_row (ψ : AddChar K ℂ) (c : K) {y : K} (hy : y ≠ 0) :
    (fun x => kernel ψ c x y) = spike ψ (c/y) := by
  funext x
  simp [kernel, spike, hy, div_eq_mul_inv, mul_comm, mul_assoc]

def alternating (h : Fin j → K) (x : K) :=
  ∑ ω, Sampling.Poles.sign K ω * (x + cubeShift h ω)⁻¹

theorem no_horizontal_pole (ψ : AddChar K ℂ) (c : K) (h : Fin j → K) (x : K)
    (hx : ∀ ω, x + cubeShift h ω ≠ 0) :
    differenced (kernel ψ c) h x = spike ψ (c * alternating h x) := by
  funext y
  by_cases hy : y = 0
  · subst y
    rw [differenced, mixedCubeProduct, prod_eq_zero (mem_univ (fun _ => false)) (by simp [kernel])]
    simp [spike]
  · change mixedCubeProduct (fun _ => fun t => kernel ψ c t y) h x = _
    rw [kernel_row ψ c hy, cube_signal ψ _ h x hx, spike, ite_eq_right hy, alternating]
    congr 1
    rw [div_eq_mul_inv, mul_right_comm]

omit [Fintype K] in
theorem at_horizontal_pole (ψ : AddChar K ℂ) (c : K) (h : Fin j → K) (x : K)
    (hx : ¬∀ ω, x + cubeShift h ω ≠ 0) :
    differenced (kernel ψ c) h x = fun _ => 0 := by
  push Not at hx
  obtain ⟨ω,hω⟩ := hx
  funext y
  rw [differenced, mixedCubeProduct, prod_eq_zero (mem_univ ω) (by simp [kernel,hω])]

theorem zero_moment (m : ℕ) :
    gowersMoment m (fun _ : K => 0) = 0 := by
  induction m with
  | zero => simp [gowersMoment]
  | succ m ih =>
    rw [gowersMoment]
    have hz (d : K) : multiplicativeDerivative (fun _ : K => 0) d = fun _ => 0 := by
      funext y
      simp [multiplicativeDerivative]
    simp_rw [hz, ih]
    exact Fintype.expect_const _

theorem slice_bound (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hm : 0 < m)
    (h : Fin j → K) (x : K) :
    (gowersMoment m (differenced (kernel ψ c) h x)).re ≤
      (if rootTest (Sampling.Poles.sign K) h x then (1:ℝ) else 0) +
        2^(m+2) / (Fintype.card K:ℝ) := by
  by_cases hx : ∀ ω, x + cubeShift h ω ≠ 0
  · rw [no_horizontal_pole ψ c h x hx]
    by_cases hz : alternating h x = 0
    · rw [ite_eq_left (show rootTest (Sampling.Poles.sign K) h x from ⟨hx,hz⟩)]
      refine (Complex.re_le_norm _).trans ((Sampling.moment_trivial m ?_).trans ?_)
      · intro y
        unfold spike
        split <;> simp [AddChar.norm_apply]
      · exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right (fun H => hz H.2), zero_add]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact (Complex.re_le_norm _).trans (spike_bound hψ (mul_ne_zero hc hz) k)
  · rw [at_horizontal_pole ψ c h x hx, zero_moment, ite_eq_right (fun H => hx H.1)]
    simp only [Complex.zero_re, zero_add]
    positivity

theorem kernel_mean (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hm : 0 < m)
    (hj : 0 < j) (u v : K) :
    (boxPhaseMoment (m+j) (panel m j (kernel ψ c) u v)).re ≤
      (2*2^j + 2^(m+2) : ℝ) / Fintype.card K := by
  rw [panel_moment hm hj]
  simp only [expect_re]
  refine (expect_le_expect (fun h _ => expect_le_expect (fun x _ =>
    slice_bound hψ hc hm h x))).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const]
  rw [add_div]
  exact add_le_add (roots_average (c := Sampling.Poles.sign (k := j) K) (by simp [Sampling.Poles.sign])) le_rfl

/-- Unequal numbers of factors on the two axes are allowed. -/
theorem kernel_cancellation (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hm : 0 < m)
    (hj : 0 < j) (u v : K) (W : Fin (m+j) → (Fin (m+j) → K) → ℂ)
    (hw : ∀ i t, ‖W i t‖ ≤ 1) (hmiss : ∀ i, MissesBoxCoordinate (W i) i) :
    ‖𝔼 t, panel m j (kernel ψ c) u v t * ∏ i, W i t‖ ^ (2 ^ (m+j)) ≤
      (2*2^j + 2^(m+2) : ℝ) / Fintype.card K := by
  exact (boxTest_cauchySchwarz_of_pos (by omega : 0 < m+j) _ W hw hmiss).trans
    (kernel_mean hψ hc hm hj u v)

theorem balanced_cancellation (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (hj : 0 < j)
    (u v : K) (W : Fin (j+j) → (Fin (j+j) → K) → ℂ)
    (hw : ∀ i t, ‖W i t‖ ≤ 1) (hmiss : ∀ i, MissesBoxCoordinate (W i) i) :
    ‖𝔼 t, panel j j (kernel ψ c) u v t * ∏ i, W i t‖ ^ (4 ^ j) ≤
      (6*2^j : ℝ) / Fintype.card K := by
  have H := kernel_cancellation hψ hc hj hj u v W hw hmiss
  rw [pow_add, ← mul_pow, show (2:ℕ)*2 = 4 by decide] at H
  exact H.trans_eq (by rw [pow_add]; ring)

end Rectangles

end
end
end Complements
