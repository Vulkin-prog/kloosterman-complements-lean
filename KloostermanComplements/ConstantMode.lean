module

public import KloostermanComplements.ReciprocalTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The constant mode with primitivity and an arbitrary periodic coefficient -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open ArithmeticFunction
open scoped Moebius

variable {S A B R : ℝ} {M n d p : ℕ} [NeZero d] {s : Finset Point}
  {F : Point → ℂ} {g : Residue d → ℂ}

omit [NeZero d] in
theorem trivial_sum (s : Finset Point) (hg : ∀ a, ‖g a‖ ≤ 1) (hf : ∀ x, ‖F x‖ ≤ 1) :
    ‖∑ x ∈ s, g (red d x) * F x‖ ≤ (s.card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := s) (fun x _ =>
    (norm_mul (g (red d x)) (F x)).le.trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (hf _)))

theorem Tests.visible_sum (h : Tests s F B) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) (hs : s ⊆ square S) (hn : ∀ x ∈ s, x ≠ 0)
    (ha : 0 < A) :
    ‖∑ x ∈ visible s, g (red d x) * F x‖ ≤ A*(d*B) + 18*S^2/A := by
  have hp := h.nonneg
  let G (x : Point) := g (red d x)*F x
  let f (i : ℕ) := ‖∑ x ∈ Columns.divisible s i, G x‖
  change ‖∑ x ∈ visible s, G x‖ ≤ _
  rw [remove_primitive hs hn]
  refine le_trans (b := ∑ b ∈ Icc 1 ⌊S⌋₊, f b) ?_ ?_
  · refine (norm_sum_le _ _).trans (sum_le_sum (fun b _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (FreeNumerator.mu_bound b)
  rw [show 18*S^2/A = 9*S^2*(2/A) by ring]
  apply divisor_split ha (by positivity) (by positivity)
  · intro i hi
    exact Periodic.test hg (h.divisible (mem_Icc.mp hi).1)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hh : (i:ℝ) ≤ S := (Nat.cast_le.mpr hu).trans
      (Nat.floor_le (by by_contra! hS; rw [Nat.floor_of_nonpos hS.le] at hu; omega))
    rw [mul_div_assoc,← div_pow]
    exact (trivial_sum _ hg hf).trans (divisible_card hs hl hh)

variable [Fact p.Prime]

def budget (Q : Quad p) (S A : ℝ) (M n d : ℕ) :=
  A * (d * (overhead M ^ (n+8) * Q.base S)) + 18*S^2/A

/-- Uniform in the cuts and the coefficient. It is also valid for $d=1$. -/
theorem Quad.constant {Q : Quad p} (h : Q.Proper R) (hs : 1 ≤ S)
    (hc : 4*R*S ≤ M) (hr : Region S M n s) (hn : ∀ x ∈ s, x ≠ 0)
    (hg : ∀ a, ‖g a‖ ≤ 1) (ha : 0 < A) :
    ‖∑ x ∈ visible s, g (red d x) * Q.weight x‖ ≤ budget Q S A M n d :=
  (Q.region h hs hc hr).visible_sum Q.bound hg hr.inside hn ha

end Columns

end Plane

end
end
end Complements
