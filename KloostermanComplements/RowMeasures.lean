module

public import KloostermanComplements.Popular
public import KloostermanComplements.CircleError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrete row measures, including countable support and missing mass -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

structure Law (ι : Type*) (M Z b : ℝ) where
  wt : ℤ → ι → ℝ
  arg : ℤ → ι → ℝ
  pos : ∀ i ∈ dyad M, ∀ k, 0 ≤ wt i k
  finite : ∀ i ∈ dyad M, Summable (wt i)
  mass : ∀ i ∈ dyad M, ∑' k, wt i k ≤ 1
  window : ∀ i ∈ dyad M, ∀ k, 0 < wt i k → Near (i*arg i k-b) (Z/M)

variable {ι κ τ : Type*} {M Z b : ℝ} {a x y : ℤ} {α ξ ζ : ℝ}

namespace Law
variable (W : Law ι M Z b)

def mean (i : ℤ) (F : ℝ → ℝ) := ∑' k, W.wt i k * F (W.arg i k)

theorem nonneg (ha : a ∈ dyad M) {F : ℝ → ℝ} (hf : ∀ x, 0 ≤ F x) : 0 ≤ W.mean a F :=
  tsum_nonneg fun k => mul_nonneg (W.pos a ha k) (hf _)

theorem summable (ha : a ∈ dyad M) {F : ℝ → ℝ} {B : ℝ} (hf : ∀ x, 0 ≤ F x ∧ F x ≤ B) :
    Summable fun k => W.wt a k * F (W.arg a k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (W.pos _ ha k) (hf _).1)
    (fun k => mul_le_mul_of_nonneg_left (hf _).2 (W.pos _ ha k)) ((W.finite a ha).mul_right B)

theorem bounded (ha : a ∈ dyad M) {F : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x, 0 ≤ F x) (hu : ∀ x, Near (a*x-b) (Z/M) → F x ≤ B) :
    W.mean a F ≤ B := by
  have he (k : ι) : W.wt a k * F (W.arg a k) ≤ W.wt a k * B := by
    rcases (W.pos a ha k).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hu _ (W.window a ha k h)) h.le
  have hh := (W.finite a ha).mul_right B
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (W.pos _ ha k) (hf _)) he hh
  refine (hs.tsum_le_tsum he hh).trans ?_
  rw [tsum_mul_right]
  exact mul_le_of_le_one_left hb (W.mass _ ha)

theorem choose (hm : 1 ≤ M) (hz : 1 ≤ Z) (ha : a ∈ dyad M)
    (F : ℝ → ℝ) (hf : ∀ x, 0 ≤ F x) :
    ∃ x, Near (a*x-b) (Z/M) ∧ W.mean a F ≤ F x := by
  by_contra! h
  have hp := zero_lt_one.trans_le hm
  have hn := hp.trans (mem_dyad.mp ha).1
  have he : Near ((a:ℝ)*(b/a)-b) (Z/M) := by
    rw [mul_div_cancel₀ _ hn.ne',sub_self]
    exact Near.abs (by rw [abs_zero];exact div_nonneg (zero_le_one.trans hz) hp.le)
  have ht := (hf _).trans_lt (h _ he)
  have hd (k : ι) (hk : 0 < W.wt a k) : W.wt a k * F (W.arg a k) < W.wt a k * W.mean a F :=
    mul_lt_mul_of_pos_left (h _ (W.window a ha k hk)) hk
  have hu (k : ι) : W.wt a k * F (W.arg a k) ≤ W.wt a k * W.mean a F := by
    rcases (W.pos a ha k).eq_or_lt with hk|hk
    · rw [← hk,zero_mul,zero_mul]
    exact (hd k hk).le
  have hpos : ∃ k, 0 < W.wt a k := by
    by_contra! he
    have hh : W.mean a F = 0 := by
      unfold mean
      have hz (k : ι) := le_antisymm (he k) (W.pos _ ha k)
      simp only [hz,zero_mul,tsum_zero]
    exact ht.ne hh.symm
  obtain ⟨k,hk⟩ := hpos
  have ht' := (W.finite a ha).mul_right (W.mean a F)
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (W.pos _ ha k) (hf _)) hu ht'
  have hv := Summable.tsum_lt_tsum hu (hd k hk) hs ht'
  rw [tsum_mul_right] at hv
  exact hv.not_ge (mul_le_of_le_one_left ht.le (W.mass a ha))

end Law

end Rows

end
end
end Complements
