module

public import KloostermanComplements.WindowLift
public import KloostermanComplements.MeanEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging the positive box estimates over arbitrary finite sets -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}

theorem finite_square (hs : s.Nonempty) (F : ι → ℝ) :
    (𝔼 i ∈ s, F i)^2 ≤ 𝔼 i ∈ s, (F i)^2 := by
  simpa only [one_pow,mul_one,expect_const hs] using
    expect_mul_sq_le_sq_mul_sq s F (fun _ => 1)

theorem power_mean (hs : s.Nonempty) (F : ι → ℝ) (hf : ∀ i, 0 ≤ F i)
    (n : ℕ) : (𝔼 i ∈ s, F i)^(2^n) ≤ 𝔼 i ∈ s, (F i)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [pow_succ 2 n,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (expect_nonneg fun _ _ => hf _) _) ih 2).trans
      (finite_square hs _)

theorem root_mean (hs : s.Nonempty) (F : ι → ℝ) (hf : ∀ i, 0 ≤ F i) :
    (𝔼 i ∈ s, √(F i)) ≤ √(𝔼 i ∈ s, F i) := by
  apply Real.le_sqrt_of_sq_le
  refine (finite_square hs _).trans_eq ?_
  exact expect_congr rfl fun _ _ => sq_sqrt (hf _)

theorem roots (hs : s.Nonempty) (ht : t.Nonempty) (F : ι → κ → ℝ)
    (hf : ∀ i j, 0 ≤ F i j) :
    (𝔼 i ∈ s, 𝔼 j ∈ t, √(F i j)) ≤ √(𝔼 i ∈ s, 𝔼 j ∈ t, F i j) :=
  le_trans (expect_le_expect fun i _ => root_mean ht (F i) (hf i))
    (root_mean hs _ (fun i => expect_nonneg fun _ _ => hf i _))

theorem double_bound (hs : s.Nonempty) (ht : t.Nonempty)
    {A E : ι → κ → ℝ} {a b d L H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (he : ∀ i j, 0 ≤ E i j) (hu : (𝔼 i ∈ s, 𝔼 j ∈ t, E i j) ≤ L)
    (hf : ∀ i j, A i j ≤ a*(d+b*√(H+E i j))) :
    (𝔼 i ∈ s, 𝔼 j ∈ t, A i j) ≤ a*(d+b*√(H+L)) := by
  have hh := roots hs ht (fun i j => H+E i j) (fun i j => add_nonneg hH (he i j))
  simp only [expect_add_distrib,expect_const hs,expect_const ht] at hh
  refine le_trans (expect_le_expect fun i _ => expect_le_expect fun j _ => hf i j) ?_
  simp only [← mul_expect,expect_add_distrib,expect_const hs,expect_const ht]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (hh.trans (Real.sqrt_le_sqrt (by linarith))) hb) _) ha

end Products

end
end
end Complements
