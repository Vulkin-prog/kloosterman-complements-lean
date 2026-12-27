module

public import KloostermanComplements.Gaps
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real representatives and explicit errors modulo one -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

/-- Distance at most w from an integer. Frequencies are arbitrary real lifts. -/
def Near (x w : ℝ) := ∃ k : ℤ, |x-k| ≤ w

def distZ (x : ℝ) := |x-round x|

variable {x y w v : ℝ} {a b k : ℤ}

theorem near_iff : Near x w ↔ distZ x ≤ w := by
  constructor
  · rintro ⟨k,hk⟩
    exact (round_le x k).trans hk
  · exact fun h => ⟨_,h⟩

namespace Near

theorem mono (h : Near x w) (he : w ≤ v) : Near x v :=
  near_iff.mpr ((near_iff.mp h).trans he)

theorem nonneg (h : Near x w) : 0 ≤ w := (abs_nonneg _).trans (near_iff.mp h)

theorem abs (h : |x| ≤ w) : Near x w := ⟨0,by simpa using h⟩

theorem int (k : ℤ) : Near (k:ℝ) 0 := ⟨k,by simp⟩

theorem add (h : Near x w) (hy : Near y v) : Near (x+y) (w+v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,by rw [Int.cast_add,add_sub_add_comm];exact (abs_add_le ..).trans (add_le_add hi hj)⟩

theorem sub (h : Near x w) (hy : Near y v) : Near (x-y) (w+v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := hy
  exact ⟨i-j,by rw [Int.cast_sub,sub_sub_sub_comm];exact (abs_sub ..).trans (add_le_add hi hj)⟩

theorem neg (h : Near x w) : Near (-x) w := by
  obtain ⟨i,hi⟩ := h
  exact ⟨-i,by rw [Int.cast_neg,neg_sub_neg,abs_sub_comm];exact hi⟩

theorem mul (h : Near x w) (a : ℤ) : Near (a*x) (|(a:ℝ)| * w) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨a*i,by rw [Int.cast_mul,← mul_sub,abs_mul];exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)⟩

theorem mul_le (h : Near x w) (a : ℤ) (ha : |(a:ℝ)| ≤ v) : Near (a*x) (v*w) :=
  (h.mul a).mono (mul_le_mul_of_nonneg_right ha h.nonneg)

theorem change (h : Near x w) (he : x = y) (hu : w ≤ v) : Near y v := he ▸ h.mono hu

theorem small (h : Near x w) (hx : |x| ≤ 1/2) : |x| ≤ w := by
  obtain ⟨i,hi⟩ := h
  by_cases he : i = 0
  · simpa [he] using hi
  have hh : (1:ℝ) ≤ |(i:ℝ)| := by
    exact_mod_cast (show 1 ≤ |i| from abs_pos.mpr he)
  have ht := abs_sub (x:ℝ) (x-i)
  rw [sub_sub_cancel] at ht
  linarith

end Near

end Rows

end
end
end Complements
