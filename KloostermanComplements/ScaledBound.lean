module

public import KloostermanComplements.ScaleTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform power saving for every admissible family of scales -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {r p d : ℕ} {Y : ℝ}

namespace Scales
variable (E : Scales r)

variable [NeZero d] {s : Finset Point}

theorem large (F : Data d r) (hr : 0 < r)
    (hy : 4096 ≤ Y) (hd : (d:ℝ) ≤ Y^E.b)
    (hk : F.k*F.D ≠ 0) (hk' : |((F.k*F.D:ℤ):ℝ)| ≤ Y^(2-E.κ))
    (hu : ∀ i, size (F.l i) ≤ Y^(1/12:ℝ)) (h₀ : ∀ i, F.l i ≠ 0)
    (hs : Filled s) (hS : s ⊆ square (E.outer Y))
    (ho : ∀ v ∈ visible s, Observed (E.separation Y) (F.o v) v) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ constant E.n r * Y^(2-E.σ) := by
  have hh : 1 < Y := by linarith
  obtain ⟨p,hp,hl,hb,hn⟩ := E.choose hh hk hk'
  let : Fact p.Prime := ⟨hp⟩
  have hu' := (Real.rpow_le_rpow_of_exponent_le hh.le
    (by linarith [E.alo] : 1/12 ≤ E.a)).trans_lt hl
  have ht : 0 < E.separation Y := by unfold separation; positivity
  exact (F.finite_complement hr (E.large_mod hh.le hl hd) hn hs (E.large_box hy hb)
    hu hu' h₀ ht ho hS (E.saving_nonneg (by linarith : 0 ≤ Y))
    (E.saving_ok hh.le hl.le hb hd) (E.ratio_large hh.le) E.n).trans
      (E.envelope_power hh.le hl.le hk')

omit [NeZero d] in
theorem small_box (F : Data d r) (hy : 1 ≤ Y) (hy' : Y ≤ 4096)
    (hS : s ⊆ square (E.outer Y)) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ 147456*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  have hc : (visible s).card ≤ (square (E.outer Y)).card :=
    card_le_card (Subset.trans (filter_subset _ _) hS)
  refine (bounded_sum _ _ 1 fun v _ => F.term_bound _).trans ?_
  rw [mul_one]
  refine ((Nat.cast_le.mpr hc).trans (square_size (hy.trans (E.outer_large hy)))).trans ?_
  calc
    _ = 36*Y^((1+E.h)*2) := by
      rw [power₂ h.le,outer]
      ring
    _ ≤ 36*Y^(1+(2-E.σ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.blocked,E.ahi])) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add h,Real.rpow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def cost (n r : ℕ) := constant n r + 147456

theorem cost_pos (n r : ℕ) : 0 < cost n r :=
  add_pos (constant_pos _ _) (by norm_num)

theorem weighted (F : Data d r) (hr : 0 < r)
    (hy : 1 ≤ Y) (hd : (d:ℝ) ≤ Y^E.b)
    (hk : F.k*F.D ≠ 0) (hk' : |((F.k*F.D:ℤ):ℝ)| ≤ Y^(2-E.κ))
    (hu : ∀ i, size (F.l i) ≤ Y^(1/12:ℝ)) (h₀ : ∀ i, F.l i ≠ 0)
    (hs : Filled s) (hS : s ⊆ square (E.outer Y))
    (ho : ∀ v ∈ visible s, Observed (E.separation Y) (F.o v) v) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ cost E.n r * Y^(2-E.σ) := by
  rw [cost,add_mul]
  have hc := constant_pos E.n r
  rcases le_total Y 4096 with h|h
  · exact (E.small_box F hy h hS).trans (le_add_of_nonneg_left (by positivity))
  exact (E.large F hr h hd hk hk' hu h₀ hs hS ho).trans (le_add_of_nonneg_right (by positivity))

end Scales

end Plane

end
end
end Complements
