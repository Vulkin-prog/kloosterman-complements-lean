module

public import KloostermanComplements.SeparateOnce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent indices after two separations -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ τ σ I : Type*} [AddCommGroup K] [Fintype K]
  [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
  [Fintype τ] [Nonempty τ] [Fintype σ] [Nonempty σ] [Fintype I] [Nonempty I]

def shared (X : I → ι → K) (A : I → κ → K) (V : K → ℂ) :=
  𝔼 i, two (X i) (A i) V

def independent (X : I → ι → K) (V : K → ℂ) :=
  𝔼 k, 𝔼 i, 𝔼 j, three (X i) (X j) (X k) V

def fourthEntry (A : I → κ → K) (i j k : I) :=
  minus (minus (A i) (A k)) (minus (A j) (A k))

theorem separate_extra (X : I → ι → K) (A : I → κ → K) (Z : τ → K) {V : K → ℂ}
    (hv : UnitBound V) :
    (𝔼 n, three (X n) Z (A n) V)^8 ≤ 𝔼 i, 𝔼 j,
      four (X i) (X j) Z (minus (A i) (A j)) V := by
  have he (n : I) := three_comm (X n) Z (A n) V
  have ht (i j : I) := four_comm (X i) (X j) Z (minus (A i) (A j)) V
  simp_rw [he,ht]
  unfold four
  simp only [three]
  rw [expect_comm]
  have hs : (𝔼 t, 𝔼 n, two (X n) (A n) (diff V (step Z t)))^8 ≤
      𝔼 t, (𝔼 n, two (X n) (A n) (diff V (step Z t)))^8 :=
    expect_pow_two_pow_le 3 _ fun _ => expect_nonneg fun _ _ => two_nn _ _ _
  refine (hs.trans (expect_le_expect (fun t _ => separate X A (hv.diff (step Z t))))).trans_eq ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem separate_twice (X : I → ι → K) (A : I → κ → K) {V : K → ℂ} (hv : UnitBound V) :
    shared X A V ^ 64 ≤ 𝔼 k, 𝔼 i, 𝔼 j,
      four (X i) (X j) (X k) (fourthEntry A i j k) V := by
  have he := separate X A hv
  rw [expect_comm (f := fun i j => three (X i) (X j) (minus (A i) (A j)) V)] at he
  rw [shared,show 64 = 8*8 by decide,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) he 8).trans ?_
  refine (expect_pow_two_pow_le 3 _ (fun _ => expect_nonneg fun _ _ => three_nn _ _ _ _)).trans ?_
  exact expect_le_expect fun k _ => separate_extra X (fun i => minus (A i) (A k)) (X k) hv

end Shifts

end
end
end Complements
