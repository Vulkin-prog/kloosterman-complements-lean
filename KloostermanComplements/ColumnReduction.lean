module

public import KloostermanComplements.ShortDirection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Completing a short primitive vector to a reduced basis -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

theorem shorten_coordinate {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    ∃ z : ℤ, |((b + z*a:ℤ):ℝ)| ≤ |(a:ℝ)| := by
  refine ⟨-(b/a),?_⟩
  have he : b + -(b/a)*a = b%a := by
    rw [neg_mul]; linarith [Int.ediv_mul_add_emod b a]
  rw [he, ← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg _ ha), ← Int.cast_abs]
  exact_mod_cast (Int.emod_lt_abs b ha).le

theorem det_scale (a b c d P : ℝ) (he : |a*d-b*c| = P)
    (hc : |c| ≤ |a|) (hb : |b| ≤ |a|) (hs : |a|^2 ≤ P) :
    |a| * |d| ≤ 2*P := by
  have h := abs_sub_abs_le_abs_sub (a*d) (b*c)
  rw [he,abs_mul,abs_mul] at h
  nlinarith [mul_le_mul hb hc (abs_nonneg _) (abs_nonneg _)]

theorem primitive.complete {b : Point} (hb : primitive b) (P : ℤ) :
    ∃ c, det b c = P := by
  obtain ⟨a,d,he⟩ := hb
  refine ⟨(-P*d,P*a),?_⟩
  simp only [det]
  linear_combination P*he

variable {b c : Point} {p : ℕ}

theorem det_abs (h : det b c = (p:ℤ)) :
    |(b.1:ℝ)*c.2 - (b.2:ℝ)*c.1| = (p:ℝ) := by
  rw [show (b.1:ℝ)*c.2 - (b.2:ℝ)*c.1 = ((det b c:ℤ):ℝ) by simp [det], h]
  simp

theorem size_product (hb : size b ≤ √p) : size b * size b ≤ (p:ℝ) := by
  have hv := mul_le_mul hb hb (size_nonneg _) (Real.sqrt_nonneg _)
  simpa only [Real.mul_self_sqrt (Nat.cast_nonneg p)] using hv

theorem reduced_size (hs : size b ≤ √p) (he : det b c = (p:ℤ))
    (hc : (|(b.1:ℝ)| = size b ∧ |(c.1:ℝ)| ≤ size b) ∨
      (|(b.2:ℝ)| = size b ∧ |(c.2:ℝ)| ≤ size b)) :
    size b * size c ≤ 2*(p:ℝ) := by
  have H := size_product hs
  rw [show size c = max |(c.1:ℝ)| |(c.2:ℝ)| from rfl, mul_max_of_nonneg _ _ (size_nonneg b)]
  rcases hc with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine max_le ((mul_le_mul_of_nonneg_left h₂ (size_nonneg _)).trans
      (H.trans (by linarith [Nat.cast_nonneg (α := ℝ) p]))) ?_
    have h := det_scale _ _ _ _ _ (det_abs he)
    rw [h₁] at h
    exact h h₂ (size_snd _) (by rw [sq]; exact H)
  · refine max_le ?_ ((mul_le_mul_of_nonneg_left h₂ (size_nonneg _)).trans
      (H.trans (by linarith [Nat.cast_nonneg (α := ℝ) p])))
    have h := det_scale (b.2:ℝ) (b.1:ℝ) c.2 c.1 p
      ((abs_sub_comm _ _).trans (det_abs he))
    rw [h₁] at h
    exact h h₂ (size_fst _) (by rw [sq]; exact H)

theorem primitive.reduced (hb : primitive b) (hs : size b ≤ √p) :
    ∃ c, det b c = (p:ℤ) ∧ size b * size c ≤ 2*(p:ℝ) := by
  obtain ⟨c,hc⟩ := hb.complete p
  have H := size_pos hb.nonzero
  by_cases h : |(b.1:ℝ)| = size b
  · have hn : b.1 ≠ 0 := by intro hh; rw [← h,hh] at H; simp at H
    obtain ⟨z,hz⟩ := shorten_coordinate hn c.1
    have e : det b (shift c b z) = (p:ℤ) := (shift_det b c z).trans hc
    exact ⟨_,e,reduced_size hs e (Or.inl ⟨h,hz.trans_eq h⟩)⟩
  · have h' : |(b.2:ℝ)| = size b := by
      rcases max_choice |(b.1:ℝ)| |(b.2:ℝ)| with h₁ | h₂
      · exact (h h₁.symm).elim
      exact h₂.symm
    have hn : b.2 ≠ 0 := by intro hh; rw [← h',hh] at H; simp at H
    obtain ⟨z,hz⟩ := shorten_coordinate hn c.2
    have e : det b (shift c b z) = (p:ℤ) := (shift_det b c z).trans hc
    exact ⟨_,e,reduced_size hs e (Or.inr ⟨h',hz.trans_eq h'⟩)⟩

end Plane

end
end
end Complements
