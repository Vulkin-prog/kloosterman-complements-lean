module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (adapted from
   Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSmallTypeII).
   The upstream notices and attributions are retained. -/
public import Conjectures.RoughFouvry

/- The single-modulus argument in this file is adapted from Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSmallTypeII.
   We need a different range to lower the sifting limit in Lemma 14.1.
   The short factor can run from x^(1/2500) to 8 x^(33/200).
   The loss parameter used in Fouvry's estimate is independent of the width
   parameter in the prime decomposition. -/

@[expose] public section

-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallTypeII
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma bp4_restrictedConv_comm (I₁ I₂ : Finset ℕ) (f₁ f₂ : ℕ → ℂ) :
    restrictedConv I₁ I₂ f₁ f₂ = restrictedConv I₂ I₁ f₂ f₁ := by
  funext r
  dsimp [restrictedConv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.mul_comm a b, mul_comm (f₁ a) (f₂ b)]

lemma bp4_sum_three_eq_sum_restrictedConv
    {I₁ I₂ I₃ J₂₃ J₁₂₃ : Finset ℕ} {f₁ f₂ f₃ : ℕ → ℂ} {w : ℕ → ℂ}
    (hJ23 : ∀ b ∈ I₂, ∀ c ∈ I₃, b * c ∈ J₂₃)
    (hJ123 : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, a * (b * c) ∈ J₁₂₃) :
    (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, f₁ a * f₂ b * f₃ c * w (a * b * c)) =
      ∑ r ∈ J₁₂₃, restrictedConv I₁ J₂₃ f₁ (restrictedConv I₂ I₃ f₂ f₃) r * w r := by
  have hL :
      (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, f₁ a * f₂ b * f₃ c * w (a * b * c)) =
      ∑ a ∈ I₁, ∑ u ∈ J₂₃, f₁ a * restrictedConv I₂ I₃ f₂ f₃ u * w (a * u) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := sum_mul_eq_sum_restrictedConv (I₁ := I₂) (I₂ := I₃) (J := J₂₃)
      (f₁ := f₂) (f₂ := f₃) (w := fun u => f₁ a * w (a * u)) hJ23
    calc
      (∑ b ∈ I₂, ∑ c ∈ I₃, f₁ a * f₂ b * f₃ c * w (a * b * c))
          = ∑ b ∈ I₂, ∑ c ∈ I₃, f₂ b * f₃ c * (f₁ a * w (a * (b * c))) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Nat.mul_assoc]; ring
      _ = ∑ u ∈ J₂₃, restrictedConv I₂ I₃ f₂ f₃ u * (f₁ a * w (a * u)) := h1
      _ = ∑ u ∈ J₂₃, f₁ a * restrictedConv I₂ I₃ f₂ f₃ u * w (a * u) := by
        refine Finset.sum_congr rfl fun u _ => by ring
  rw [hL]

  dsimp [restrictedConv]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  symm
  rw [Finset.sum_comm]
  have hSw :
      (∑ a ∈ I₁, ∑ r ∈ J₁₂₃, ∑ u ∈ J₂₃,
          if a * u = r then f₁ a * (∑ b ∈ I₂, ∑ c ∈ I₃, if b * c = u then f₂ b * f₃ c else 0) * w r else 0) =
      ∑ a ∈ I₁, ∑ u ∈ J₂₃, ∑ r ∈ J₁₂₃,
          if a * u = r then f₁ a * (∑ b ∈ I₂, ∑ c ∈ I₃, if b * c = u then f₂ b * f₃ c else 0) * w r else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hSw]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun u _ => ?_
  by_cases hMem : a * u ∈ J₁₂₃
  · simp only [Finset.sum_ite_eq, hMem, ↓reduceIte]
  · simp only [Finset.sum_ite_eq, hMem, ↓reduceIte]
    have hZero : (∑ b ∈ I₂, ∑ c ∈ I₃, if b * c = u then f₂ b * f₃ c else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
      split_ifs with hbc
      · exfalso; exact hMem (hbc ▸ hJ123 a ha b hb c hc)
      · rfl
    rw [hZero, mul_zero, zero_mul]

lemma bp4_sum_four_eq_sum_restrictedConv
    {I₁ I₂ I₃ I₄ J₁₂ J₃₄ J₁₂₃₄ : Finset ℕ} {f₁ f₂ f₃ f₄ : ℕ → ℂ} {w : ℕ → ℂ}
    (hJ12 : ∀ a ∈ I₁, ∀ b ∈ I₂, a * b ∈ J₁₂)
    (hJ34 : ∀ c ∈ I₃, ∀ d ∈ I₄, c * d ∈ J₃₄)
    (hJ1234 : ∀ u ∈ J₁₂, ∀ v ∈ J₃₄, u * v ∈ J₁₂₃₄) :
    (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, ∑ d ∈ I₄, f₁ a * f₂ b * f₃ c * f₄ d * w (a * b * c * d)) =
      ∑ s ∈ J₁₂₃₄,
        restrictedConv J₁₂ J₃₄ (restrictedConv I₁ I₂ f₁ f₂) (restrictedConv I₃ I₄ f₃ f₄) s * w s := by
  have h1 :
      (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ c ∈ I₃, ∑ d ∈ I₄, f₁ a * f₂ b * f₃ c * f₄ d * w (a * b * c * d)) =
      ∑ a ∈ I₁, ∑ b ∈ I₂, ∑ v ∈ J₃₄, f₁ a * f₂ b * restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hIn := sum_mul_eq_sum_restrictedConv (I₁ := I₃) (I₂ := I₄) (J := J₃₄)
      (f₁ := f₃) (f₂ := f₄) (w := fun v => f₁ a * f₂ b * w (a * b * v)) hJ34
    calc
      (∑ c ∈ I₃, ∑ d ∈ I₄, f₁ a * f₂ b * f₃ c * f₄ d * w (a * b * c * d))
          = ∑ c ∈ I₃, ∑ d ∈ I₄, f₃ c * f₄ d * (f₁ a * f₂ b * w (a * b * (c * d))) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Nat.mul_assoc (a * b) c d]; ring
      _ = ∑ v ∈ J₃₄, restrictedConv I₃ I₄ f₃ f₄ v * (f₁ a * f₂ b * w (a * b * v)) := hIn
      _ = ∑ v ∈ J₃₄, f₁ a * f₂ b * restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v) := by
        refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  have h2 :
      (∑ a ∈ I₁, ∑ b ∈ I₂, ∑ v ∈ J₃₄, f₁ a * f₂ b * restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v)) =
      ∑ v ∈ J₃₄, ∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v)) := by
    calc
      _ = ∑ a ∈ I₁, ∑ v ∈ J₃₄, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by ring
      _ = _ := Finset.sum_comm
  rw [h2]
  have h3 :
      (∑ v ∈ J₃₄, ∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v))) =
      ∑ u ∈ J₁₂, ∑ v ∈ J₃₄, restrictedConv I₁ I₂ f₁ f₂ u * restrictedConv I₃ I₄ f₃ f₄ v * w (u * v) := by
    have hStep : ∀ v ∈ J₃₄,
        (∑ a ∈ I₁, ∑ b ∈ I₂, f₁ a * f₂ b * (restrictedConv I₃ I₄ f₃ f₄ v * w (a * b * v))) =
        ∑ u ∈ J₁₂, restrictedConv I₁ I₂ f₁ f₂ u * restrictedConv I₃ I₄ f₃ f₄ v * w (u * v) := fun v _ => by
      have hIn := sum_mul_eq_sum_restrictedConv (I₁ := I₁) (I₂ := I₂) (J := J₁₂)
        (f₁ := f₁) (f₂ := f₂) (w := fun u => restrictedConv I₃ I₄ f₃ f₄ v * w (u * v)) hJ12
      exact hIn.trans (Finset.sum_congr rfl fun u _ => by ring)
    rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
  rw [h3]
  exact sum_mul_eq_sum_restrictedConv hJ1234

lemma bp4_divisorBounded_mono {B₁ B₂ : ℝ} {f : ℕ → ℂ} (hB : B₁ ≤ B₂) (hf : DivisorBounded B₁ f) :
    DivisorBounded B₂ f := fun n hn => by
  have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩)
  exact (hf n hn).trans (Real.rpow_le_rpow_of_exponent_le hd1 hB)

lemma bp4_siegelWalfiszAt_mono {B₁ B₂ : ℝ} {C₁ C₂ : ℝ → ℝ} {N : ℝ} {f : ℕ → ℂ}
    (hB : B₁ ≤ B₂) (hC : ∀ A, 1 < A → 0 ≤ C₁ A ∧ C₁ A ≤ C₂ A) (hN : 1 ≤ N)
    (h : SiegelWalfiszSubintervalAt B₁ C₁ N f) :
    SiegelWalfiszAt B₂ C₂ N f := by
  have h1 := siegelWalfiszAt_of_subinterval (siegelWalfiszSubinterval_mono_B0 hB (fun A hA => (hC A hA).1) hN h)
  intro A hA d q hd hq b hcop
  exact (h1 A hA d q hd hq b hcop).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC A hA).2 (by linarith)) (by positivity))
      (Real.rpow_nonneg (Real.log_nonneg hN) A))

lemma bp4_vBounds_single_factor_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x A₁ A₂ A₃ A₄ A₅ Q₁ Q₂ : ℝ}
    {L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ L₅ U₅ : ℕ}
    {C_SW C_SW_all : ℝ → ℝ} {f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hA1pos : 0 ≤ A₁) (hA2pos : 0 ≤ A₂) (hA3pos : 0 ≤ A₃) (hA4pos : 0 ≤ A₄) (hA5pos : 0 ≤ A₅)
    (hProdLo : c₁ * x ≤ A₁ * A₂ * A₃ * A₄ * A₅) (hProdHi : A₁ * A₂ * A₃ * A₄ * A₅ ≤ c₂ * x)
    (hA1Lo : x ^ ((1 : ℝ) / 2500) ≤ A₁)
    (hA1Hi : A₁ ≤ bpTop x ε) (hNT1 : 1 ≤ A₂ * A₃ * A₄ * A₅)
    (hL1 : ⌊A₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * A₁⌋₊)
    (hL2 : ⌊A₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * A₂⌋₊)
    (hL3 : ⌊A₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * A₃⌋₊)
    (hL4 : ⌊A₄⌋₊ < L₄) (hU4 : U₄ ≤ ⌊2 * A₄⌋₊)
    (hL5 : ⌊A₅⌋₊ < L₅) (hU5 : U₅ ≤ ⌊2 * A₅⌋₊)
    (hA1ge1 : 1 ≤ A₁)
    (hCSW : ∀ A', 1 < A' → 0 ≤ C_SW A' ∧ C_SW A' ≤ C_SW_all A')
    (hDiv1 : DivisorBounded B₀ f₁) (hDiv2 : DivisorBounded B₀ f₂) (hDiv3 : DivisorBounded B₀ f₃)
    (hDiv4 : DivisorBounded B₀ f₄) (hDiv5 : DivisorBounded B₀ f₅)
    (hRough1 : RoughSupported (z0Param x) f₁)
    (hSW1 : SiegelWalfiszSubintervalAt B₀ C_SW A₁ f₁)
    (hSmallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ ((1 : ℝ) / 2500) ≤ N' →
      N' ≤ 8 * bpTop x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α →
      SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ u₁ ∈ Finset.Icc L₁ U₁, ∑ u₂ ∈ Finset.Icc L₂ U₂, ∑ u₃ ∈ Finset.Icc L₃ U₃,
          ∑ u₄ ∈ Finset.Icc L₄ U₄, ∑ u₅ ∈ Finset.Icc L₅ U₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ *
              apWeightC a (q₁ * q₂) (u₁ * u₂ * u₃ * u₄ * u₅)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  let I₁ := Finset.Icc L₁ U₁
  let I₂ := Finset.Icc L₂ U₂
  let I₃ := Finset.Icc L₃ U₃
  let I₄ := Finset.Icc L₄ U₄
  let I₅ := Finset.Icc L₅ U₅
  let J₂₃ := Finset.Ioc ⌊A₂ * A₃⌋₊ ⌊4 * (A₂ * A₃)⌋₊
  let J₄₅ := Finset.Ioc ⌊A₄ * A₅⌋₊ ⌊4 * (A₄ * A₅)⌋₊
  let J₂₃₄₅ := Finset.Ioc ⌊A₂ * A₃ * A₄ * A₅⌋₊ ⌊(2 : ℝ) ^ 4 * (A₂ * A₃ * A₄ * A₅)⌋₊
  let f_S : ℕ → ℂ := fun r => if r ∈ I₁ then f₁ r else 0
  let f_T : ℕ → ℂ := restrictedConv J₂₃ J₄₅ (restrictedConv I₂ I₃ f₂ f₃) (restrictedConv I₄ I₅ f₄ f₅)
  have hSubI : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → U ≤ ⌊2 * A_s⌋₊ → Finset.Icc L U ⊆ dyadicIoc A_s :=
    fun hL hU u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hU⟩
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hJ23Mem : ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃, u₂ * u₃ ∈ J₂₃ := fun u₂ hu2 u₃ hu3 => by
    have := restrictedConv_mem_Ioc hA2pos hA3pos (hSubI hL2 hU2) (hSubI hL3 hU3) hu2 hu3
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hJ45Mem : ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₄ * u₅ ∈ J₄₅ := fun u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA4pos hA5pos (hSubI hL4 hU4) (hSubI hL5 hU5) hu4 hu5
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hJ2345Mem : ∀ u ∈ J₂₃, ∀ v ∈ J₄₅, u * v ∈ J₂₃₄₅ := fun u hu v hv => by
    have := restrictedConv_mem_Ioc (mul_nonneg hA2pos hA3pos) (mul_nonneg hA4pos hA5pos)
      (Subset.refl J₂₃) (Subset.refl J₄₅) hu hv
    simpa only [show (4 : ℝ) * 4 = (2 : ℝ) ^ 4 by norm_num,
      show (A₂ * A₃) * (A₄ * A₅) = A₂ * A₃ * A₄ * A₅ by ring] using this
  have hSumEq : ∀ q : ℕ,
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
        f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
      ∑ r ∈ Finset.Ioc ⌊A₁⌋₊ ⌊(2 : ℝ) ^ 1 * A₁⌋₊, ∑ s ∈ J₂₃₄₅, f_S r * f_T s * apWeightC a q (r * s) := by
    intro q
    have hIn : ∀ u₁ ∈ I₁,
        (∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
          f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
        ∑ s ∈ J₂₃₄₅, f₁ u₁ * f_T s * apWeightC a q (u₁ * s) := fun u₁ _ => by
      have h4 := bp4_sum_four_eq_sum_restrictedConv (f₁ := f₂) (f₂ := f₃) (f₃ := f₄) (f₄ := f₅)
        (w := fun s => f₁ u₁ * apWeightC a q (u₁ * s)) hJ23Mem hJ45Mem hJ2345Mem
      calc
        (∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅))
            = ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
                f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * (f₁ u₁ * apWeightC a q (u₁ * (u₂ * u₃ * u₄ * u₅))) := by
          refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₃ _ =>
            Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun u₅ _ => ?_
          rw [show u₁ * u₂ * u₃ * u₄ * u₅ = u₁ * (u₂ * u₃ * u₄ * u₅) by ring]; ring
        _ = ∑ s ∈ J₂₃₄₅, f_T s * (f₁ u₁ * apWeightC a q (u₁ * s)) := h4
        _ = ∑ s ∈ J₂₃₄₅, f₁ u₁ * f_T s * apWeightC a q (u₁ * s) := Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl hIn]
    have hSub1 : I₁ ⊆ Finset.Ioc ⌊A₁⌋₊ ⌊(2 : ℝ) ^ 1 * A₁⌋₊ := by
      simpa only [dyadicIoc, pow_one] using hSubI hL1 hU1
    symm
    rw [← Finset.sum_subset hSub1]
    · refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s _ => by simp only [f_S, hr, ↓reduceIte]
    · intro r _ hrNot
      refine Finset.sum_eq_zero fun s _ => by simp only [f_S, hrNot, ↓reduceIte, zero_mul]
  have hDivS : DivisorBounded (4 * B₀ + 3) f_S := bp4_divisorBounded_mono (B₁ := B₀) (by linarith) fun n hn => by
    dsimp [f_S]; split_ifs
    · exact hDiv1 n hn
    · simp only [norm_zero]; positivity
  have hDivT : DivisorBounded (4 * B₀ + 3) f_T := by
    have h23 := divisorBounded_restrictedConv (I₁ := I₂) (I₂ := I₃) (by linarith) (by linarith) (h1I hL2) (h1I hL3) hDiv2 hDiv3
    have h45 := divisorBounded_restrictedConv (I₁ := I₄) (I₂ := I₅) (by linarith) (by linarith) (h1I hL4) (h1I hL5) hDiv4 hDiv5
    have h1J23 : ∀ u ∈ J₂₃, 1 ≤ u := fun u hu => by have := (Finset.mem_Ioc.mp hu).1; omega
    have h1J45 : ∀ v ∈ J₄₅, 1 ≤ v := fun v hv => by have := (Finset.mem_Ioc.mp hv).1; omega
    have hTot := divisorBounded_restrictedConv (I₁ := J₂₃) (I₂ := J₄₅) (by linarith) (by linarith) h1J23 h1J45 h23 h45
    simpa only [show B₀ + B₀ + 1 + (B₀ + B₀ + 1) + 1 = 4 * B₀ + 3 by ring] using hTot
  have hRoughS : RoughSupported (z0Param x) f_S := fun n hne => by
    dsimp [f_S] at hne; split_ifs at hne with h
    · exact hRough1 n hne
    · exact absurd rfl hne
  have hSWS : ∀ j ∈ Finset.range 1, SiegelWalfiszAt (4 * B₀ + 3) C_SW_all ((2 : ℝ) ^ j * A₁) f_S := by
    intro j hj
    have hj0 : j = 0 := by have := Finset.mem_range.mp hj; omega
    subst hj0; simp only [pow_zero, one_mul]
    exact bp4_siegelWalfiszAt_mono (by linarith) hCSW hA1ge1 (siegelWalfiszSubinterval_restrict_Icc hSW1 L₁ U₁)
  dsimp only [I₁, I₂, I₃, I₄, I₅] at hSumEq
  simp_rw [hSumEq]
  exact bp_bilinear_dyadic_split (a := a) (ε := ε) (A := A) (B₀ := 4 * B₀ + 3)
    (c₁ := c₁) (c₂ := c₂) (C_st := C_st) (x := x) (N_S := A₁) (N_T := A₂ * A₃ * A₄ * A₅)
    (Q₁ := Q₁) (Q₂ := Q₂) (k_S := 1) (k_T := 4) (C_SW := C_SW_all) (f_S := f_S) (f_T := f_T)
    hx16 le_rfl (by norm_num) (by norm_num) le_rfl hA1pos hNT1
    (by linarith only [hProdLo, show A₁ * (A₂ * A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    (by linarith only [hProdHi, show A₁ * (A₂ * A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    hA1Lo (by linarith only [hA1Hi, show (0 : ℝ) ≤ bpTop x ε by dsimp [bpTop]; positivity]) hSWS
    (fun N' M' hM' hLo hHi hNlo hNhi hSW => hSmallII N' M' f_S f_T hM' hLo hHi hNlo hNhi hDivS hDivT hRoughS hSW)

lemma bp4_vBounds_two_factor_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x A₁ A₂ A₃ A₄ A₅ Q₁ Q₂ : ℝ}
    {L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ L₅ U₅ : ℕ}
    {C_SW_2 C_SW_all : ℝ → ℝ} {f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hA1pos : 0 ≤ A₁) (hA2pos : 0 ≤ A₂) (hA3pos : 0 ≤ A₃) (hA4pos : 0 ≤ A₄) (hA5pos : 0 ≤ A₅)
    (hProdLo : c₁ * x ≤ A₁ * A₂ * A₃ * A₄ * A₅) (hProdHi : A₁ * A₂ * A₃ * A₄ * A₅ ≤ c₂ * x)
    (hSlo : x ^ ((1 : ℝ) / 2500) ≤ A₁ * A₂)
    (hShi : A₁ * A₂ ≤ bpTop x ε) (hNT1 : 1 ≤ A₃ * A₄ * A₅) (hSge1 : 1 ≤ A₁ * A₂)
    (hL1 : ⌊A₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * A₁⌋₊)
    (hL2 : ⌊A₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * A₂⌋₊)
    (hL3 : ⌊A₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * A₃⌋₊)
    (hL4 : ⌊A₄⌋₊ < L₄) (hU4 : U₄ ≤ ⌊2 * A₄⌋₊)
    (hL5 : ⌊A₅⌋₊ < L₅) (hU5 : U₅ ≤ ⌊2 * A₅⌋₊)
    (hCSW : ∀ A', 1 < A' → 0 ≤ C_SW_2 A' ∧ C_SW_2 A' ≤ C_SW_all A')
    (hDiv1 : DivisorBounded B₀ f₁) (hDiv2 : DivisorBounded B₀ f₂) (hDiv3 : DivisorBounded B₀ f₃)
    (hDiv4 : DivisorBounded B₀ f₄) (hDiv5 : DivisorBounded B₀ f₅)
    (hRough1 : RoughSupported (z0Param x) f₁) (hRough2 : RoughSupported (z0Param x) f₂)
    (hSW12 : ∀ j ∈ Finset.range 2,
      SiegelWalfiszSubintervalAt (2 * B₀ + 1) C_SW_2 ((2 : ℝ) ^ j * (A₁ * A₂))
        (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₁ f₂))
    (hSmallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ ((1 : ℝ) / 2500) ≤ N' →
      N' ≤ 8 * bpTop x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α →
      SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ u₁ ∈ Finset.Icc L₁ U₁, ∑ u₂ ∈ Finset.Icc L₂ U₂, ∑ u₃ ∈ Finset.Icc L₃ U₃,
          ∑ u₄ ∈ Finset.Icc L₄ U₄, ∑ u₅ ∈ Finset.Icc L₅ U₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ *
              apWeightC a (q₁ * q₂) (u₁ * u₂ * u₃ * u₄ * u₅)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  let I₁ := Finset.Icc L₁ U₁
  let I₂ := Finset.Icc L₂ U₂
  let I₃ := Finset.Icc L₃ U₃
  let I₄ := Finset.Icc L₄ U₄
  let I₅ := Finset.Icc L₅ U₅
  let J₁₂ := Finset.Ioc ⌊A₁ * A₂⌋₊ ⌊(2 : ℝ) ^ 2 * (A₁ * A₂)⌋₊
  let J₄₅ := Finset.Ioc ⌊A₄ * A₅⌋₊ ⌊4 * (A₄ * A₅)⌋₊
  let J₃₄₅ := Finset.Ioc ⌊A₃ * A₄ * A₅⌋₊ ⌊(2 : ℝ) ^ 3 * (A₃ * A₄ * A₅)⌋₊
  let f_S : ℕ → ℂ := restrictedConv I₁ I₂ f₁ f₂
  let f_T : ℕ → ℂ := restrictedConv I₃ J₄₅ f₃ (restrictedConv I₄ I₅ f₄ f₅)
  have hSubI : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → U ≤ ⌊2 * A_s⌋₊ → Finset.Icc L U ⊆ dyadicIoc A_s :=
    fun hL hU u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hU⟩
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hJ12Mem : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, u₁ * u₂ ∈ J₁₂ := fun u₁ hu1 u₂ hu2 => by
    have := restrictedConv_mem_Ioc hA1pos hA2pos (hSubI hL1 hU1) (hSubI hL2 hU2) hu1 hu2
    simpa only [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num] using this
  have hJ45Mem : ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₄ * u₅ ∈ J₄₅ := fun u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA4pos hA5pos (hSubI hL4 hU4) (hSubI hL5 hU5) hu4 hu5
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using this
  have hJ345Mem : ∀ u₃ ∈ I₃, ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₃ * (u₄ * u₅) ∈ J₃₄₅ := fun u₃ hu3 u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA3pos (mul_nonneg hA4pos hA5pos) (hSubI hL3 hU3) (Subset.refl J₄₅) hu3 (hJ45Mem u₄ hu4 u₅ hu5)
    simpa only [show (2 : ℝ) * 4 = (2 : ℝ) ^ 3 by norm_num,
      show A₃ * (A₄ * A₅) = A₃ * A₄ * A₅ by ring] using this
  have hSumEq : ∀ q : ℕ,
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
        f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
      ∑ r ∈ J₁₂, ∑ s ∈ J₃₄₅, f_S r * f_T s * apWeightC a q (r * s) := by
    intro q
    have hIn : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂,
        (∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
          f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
        ∑ s ∈ J₃₄₅, f₁ u₁ * f₂ u₂ * f_T s * apWeightC a q (u₁ * u₂ * s) := fun u₁ _ u₂ _ => by
      have h3 := bp4_sum_three_eq_sum_restrictedConv (f₁ := f₃) (f₂ := f₄) (f₃ := f₅)
        (w := fun s => f₁ u₁ * f₂ u₂ * apWeightC a q (u₁ * u₂ * s)) hJ45Mem hJ345Mem
      calc
        (∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅))
            = ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
                f₃ u₃ * f₄ u₄ * f₅ u₅ * (f₁ u₁ * f₂ u₂ * apWeightC a q (u₁ * u₂ * (u₃ * u₄ * u₅))) := by
          refine Finset.sum_congr rfl fun u₃ _ => Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun u₅ _ => ?_
          rw [show u₁ * u₂ * u₃ * u₄ * u₅ = u₁ * u₂ * (u₃ * u₄ * u₅) by ring]; ring
        _ = ∑ s ∈ J₃₄₅, f_T s * (f₁ u₁ * f₂ u₂ * apWeightC a q (u₁ * u₂ * s)) := h3
        _ = ∑ s ∈ J₃₄₅, f₁ u₁ * f₂ u₂ * f_T s * apWeightC a q (u₁ * u₂ * s) := Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl fun u₁ hu1 => Finset.sum_congr rfl fun u₂ hu2 => hIn u₁ hu1 u₂ hu2]
    have hSw :
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ s ∈ J₃₄₅, f₁ u₁ * f₂ u₂ * f_T s * apWeightC a q (u₁ * u₂ * s)) =
        ∑ s ∈ J₃₄₅, ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, f₁ u₁ * f₂ u₂ * (f_T s * apWeightC a q (u₁ * u₂ * s)) := by
      calc
        _ = ∑ u₁ ∈ I₁, ∑ s ∈ J₃₄₅, ∑ u₂ ∈ I₂, f₁ u₁ * f₂ u₂ * (f_T s * apWeightC a q (u₁ * u₂ * s)) := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u₂ _ => by ring
        _ = _ := Finset.sum_comm
    rw [hSw]
    have hStep : ∀ s ∈ J₃₄₅,
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, f₁ u₁ * f₂ u₂ * (f_T s * apWeightC a q (u₁ * u₂ * s))) =
        ∑ r ∈ J₁₂, f_S r * f_T s * apWeightC a q (r * s) := fun s _ =>
      (sum_mul_eq_sum_restrictedConv (w := fun r => f_T s * apWeightC a q (r * s)) hJ12Mem).trans
        (Finset.sum_congr rfl fun r _ => by ring)
    rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
  have hDivS : DivisorBounded (4 * B₀ + 3) f_S :=
    bp4_divisorBounded_mono (by linarith) (divisorBounded_restrictedConv (I₁ := I₁) (I₂ := I₂) (by linarith) (by linarith) (h1I hL1) (h1I hL2) hDiv1 hDiv2)
  have hDivT : DivisorBounded (4 * B₀ + 3) f_T := by
    have h45 := divisorBounded_restrictedConv (I₁ := I₄) (I₂ := I₅) (by linarith) (by linarith) (h1I hL4) (h1I hL5) hDiv4 hDiv5
    have h1J45 : ∀ v ∈ J₄₅, 1 ≤ v := fun v hv => by have := (Finset.mem_Ioc.mp hv).1; omega
    have h345 := divisorBounded_restrictedConv (I₁ := I₃) (I₂ := J₄₅) (by linarith) (by linarith) (h1I hL3) h1J45 hDiv3 h45
    exact bp4_divisorBounded_mono (by linarith) h345
  have hRoughS : RoughSupported (z0Param x) f_S := roughSupported_restrictedConv hRough1 hRough2
  have hSWS : ∀ j ∈ Finset.range 2, SiegelWalfiszAt (4 * B₀ + 3) C_SW_all ((2 : ℝ) ^ j * (A₁ * A₂)) f_S := fun j hj =>
    bp4_siegelWalfiszAt_mono (by linarith) hCSW
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith only [this, hSge1])
      (hSW12 j hj)
  dsimp only [I₁, I₂, I₃, I₄, I₅] at hSumEq
  simp_rw [hSumEq]
  exact bp_bilinear_dyadic_split (a := a) (ε := ε) (A := A) (B₀ := 4 * B₀ + 3)
    (c₁ := c₁) (c₂ := c₂) (C_st := C_st) (x := x) (N_S := A₁ * A₂) (N_T := A₃ * A₄ * A₅)
    (Q₁ := Q₁) (Q₂ := Q₂) (k_S := 2) (k_T := 3) (C_SW := C_SW_all) (f_S := f_S) (f_T := f_T)
    hx16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (mul_nonneg hA1pos hA2pos) hNT1
    (by linarith only [hProdLo, show (A₁ * A₂) * (A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    (by linarith only [hProdHi, show (A₁ * A₂) * (A₃ * A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    hSlo (by linarith only [hShi, show (0 : ℝ) ≤ bpTop x ε by dsimp [bpTop]; positivity]) hSWS
    (fun N' M' hM' hLo hHi hNlo hNhi hSW => hSmallII N' M' f_S f_T hM' hLo hHi hNlo hNhi hDivS hDivT hRoughS hSW)

lemma bp4_vBounds_three_factor_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x A₁ A₂ A₃ A₄ A₅ Q₁ Q₂ : ℝ}
    {L₁ U₁ L₂ U₂ L₃ U₃ L₄ U₄ L₅ U₅ : ℕ}
    {C_SW_3 C_SW_all : ℝ → ℝ} {f₁ f₂ f₃ f₄ f₅ : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hA1pos : 0 ≤ A₁) (hA2pos : 0 ≤ A₂) (hA3pos : 0 ≤ A₃) (hA4pos : 0 ≤ A₄) (hA5pos : 0 ≤ A₅)
    (hProdLo : c₁ * x ≤ A₁ * A₂ * A₃ * A₄ * A₅) (hProdHi : A₁ * A₂ * A₃ * A₄ * A₅ ≤ c₂ * x)
    (hSlo : x ^ ((1 : ℝ) / 2500) ≤ A₁ * A₂ * A₃)
    (hShi : A₁ * A₂ * A₃ ≤ bpTop x ε) (hNT1 : 1 ≤ A₄ * A₅) (hSge1 : 1 ≤ A₁ * A₂ * A₃)
    (hL1 : ⌊A₁⌋₊ < L₁) (hU1 : U₁ ≤ ⌊2 * A₁⌋₊)
    (hL2 : ⌊A₂⌋₊ < L₂) (hU2 : U₂ ≤ ⌊2 * A₂⌋₊)
    (hL3 : ⌊A₃⌋₊ < L₃) (hU3 : U₃ ≤ ⌊2 * A₃⌋₊)
    (hL4 : ⌊A₄⌋₊ < L₄) (hU4 : U₄ ≤ ⌊2 * A₄⌋₊)
    (hL5 : ⌊A₅⌋₊ < L₅) (hU5 : U₅ ≤ ⌊2 * A₅⌋₊)
    (hCSW : ∀ A', 1 < A' → 0 ≤ C_SW_3 A' ∧ C_SW_3 A' ≤ C_SW_all A')
    (hDiv1 : DivisorBounded B₀ f₁) (hDiv2 : DivisorBounded B₀ f₂) (hDiv3 : DivisorBounded B₀ f₃)
    (hDiv4 : DivisorBounded B₀ f₄) (hDiv5 : DivisorBounded B₀ f₅)
    (hRough1 : RoughSupported (z0Param x) f₁) (hRough2 : RoughSupported (z0Param x) f₂)
    (hRough3 : RoughSupported (z0Param x) f₃)
    (hSW123 : ∀ j ∈ Finset.range 3,
      SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (A₁ * A₂ * A₃))
        (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc 1 ⌊4 * (A₂ * A₃)⌋₊) f₁
          (restrictedConv (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) f₂ f₃)))
    (hSmallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ ((1 : ℝ) / 2500) ≤ N' →
      N' ≤ 8 * bpTop x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α →
      SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ u₁ ∈ Finset.Icc L₁ U₁, ∑ u₂ ∈ Finset.Icc L₂ U₂, ∑ u₃ ∈ Finset.Icc L₃ U₃,
          ∑ u₄ ∈ Finset.Icc L₄ U₄, ∑ u₅ ∈ Finset.Icc L₅ U₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ *
              apWeightC a (q₁ * q₂) (u₁ * u₂ * u₃ * u₄ * u₅)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  let I₁ := Finset.Icc L₁ U₁
  let I₂ := Finset.Icc L₂ U₂
  let I₃ := Finset.Icc L₃ U₃
  let I₄ := Finset.Icc L₄ U₄
  let I₅ := Finset.Icc L₅ U₅
  let J₂₃ := Finset.Icc 1 ⌊4 * (A₂ * A₃)⌋₊
  let J₁₂₃ := Finset.Ioc ⌊A₁ * A₂ * A₃⌋₊ ⌊(2 : ℝ) ^ 3 * (A₁ * A₂ * A₃)⌋₊
  let J₄₅ := Finset.Ioc ⌊A₄ * A₅⌋₊ ⌊(2 : ℝ) ^ 2 * (A₄ * A₅)⌋₊
  let f_S : ℕ → ℂ := restrictedConv I₁ J₂₃ f₁ (restrictedConv I₂ I₃ f₂ f₃)
  let f_T : ℕ → ℂ := restrictedConv I₄ I₅ f₄ f₅
  have hSubI : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → U ≤ ⌊2 * A_s⌋₊ → Finset.Icc L U ⊆ dyadicIoc A_s :=
    fun hL hU u hu => Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hL (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2.trans hU⟩
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hJ23Mem : ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃, u₂ * u₃ ∈ J₂₃ := fun u₂ hu2 u₃ hu3 => by
    have h := restrictedConv_mem_Ioc hA2pos hA3pos (hSubI hL2 hU2) (hSubI hL3 hU3) hu2 hu3
    simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hJ123Mem : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃, u₁ * (u₂ * u₃) ∈ J₁₂₃ := fun u₁ hu1 u₂ hu2 u₃ hu3 => by
    have h23 := restrictedConv_mem_Ioc hA2pos hA3pos (hSubI hL2 hU2) (hSubI hL3 hU3) hu2 hu3
    simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h23
    have h := restrictedConv_mem_Ioc hA1pos (mul_nonneg hA2pos hA3pos) (hSubI hL1 hU1)
      (Subset.refl (Finset.Ioc ⌊A₂ * A₃⌋₊ ⌊4 * (A₂ * A₃)⌋₊)) hu1 h23
    simpa only [show (2 : ℝ) * 4 = (2 : ℝ) ^ 3 by norm_num,
      show A₁ * (A₂ * A₃) = A₁ * A₂ * A₃ by ring] using h
  have hJ45Mem : ∀ u₄ ∈ I₄, ∀ u₅ ∈ I₅, u₄ * u₅ ∈ J₄₅ := fun u₄ hu4 u₅ hu5 => by
    have := restrictedConv_mem_Ioc hA4pos hA5pos (hSubI hL4 hU4) (hSubI hL5 hU5) hu4 hu5
    simpa only [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num] using this
  have hSumEq : ∀ q : ℕ,
      (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
        f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
      ∑ r ∈ J₁₂₃, ∑ s ∈ J₄₅, f_S r * f_T s * apWeightC a q (r * s) := by
    intro q
    have hIn : ∀ u₁ ∈ I₁, ∀ u₂ ∈ I₂, ∀ u₃ ∈ I₃,
        (∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
          f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅)) =
        ∑ s ∈ J₄₅, f₁ u₁ * f₂ u₂ * f₃ u₃ * f_T s * apWeightC a q (u₁ * u₂ * u₃ * s) := fun u₁ _ u₂ _ u₃ _ => by
      have h2 := sum_mul_eq_sum_restrictedConv (f₁ := f₄) (f₂ := f₅)
        (w := fun s => f₁ u₁ * f₂ u₂ * f₃ u₃ * apWeightC a q (u₁ * u₂ * u₃ * s)) hJ45Mem
      calc
        (∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f₄ u₄ * f₅ u₅ * apWeightC a q (u₁ * u₂ * u₃ * u₄ * u₅))
            = ∑ u₄ ∈ I₄, ∑ u₅ ∈ I₅,
                f₄ u₄ * f₅ u₅ * (f₁ u₁ * f₂ u₂ * f₃ u₃ * apWeightC a q (u₁ * u₂ * u₃ * (u₄ * u₅))) := by
          refine Finset.sum_congr rfl fun u₄ _ => Finset.sum_congr rfl fun u₅ _ => ?_
          rw [show u₁ * u₂ * u₃ * u₄ * u₅ = u₁ * u₂ * u₃ * (u₄ * u₅) by ring]; ring
        _ = ∑ s ∈ J₄₅, f_T s * (f₁ u₁ * f₂ u₂ * f₃ u₃ * apWeightC a q (u₁ * u₂ * u₃ * s)) := h2
        _ = ∑ s ∈ J₄₅, f₁ u₁ * f₂ u₂ * f₃ u₃ * f_T s * apWeightC a q (u₁ * u₂ * u₃ * s) :=
          Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl fun u₁ hu1 => Finset.sum_congr rfl fun u₂ hu2 =>
      Finset.sum_congr rfl fun u₃ hu3 => hIn u₁ hu1 u₂ hu2 u₃ hu3]
    have hSw :
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, ∑ s ∈ J₄₅,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) =
        ∑ s ∈ J₄₅, ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃,
            f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) := by
      calc
        _ = ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ s ∈ J₄₅, ∑ u₃ ∈ I₃,
              f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) := by
          refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u₃ _ => by ring
        _ = ∑ u₁ ∈ I₁, ∑ s ∈ J₄₅, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃,
              f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hSw]
    have hStep : ∀ s ∈ J₄₅,
        (∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ u₃ ∈ I₃, f₁ u₁ * f₂ u₂ * f₃ u₃ * (f_T s * apWeightC a q (u₁ * u₂ * u₃ * s))) =
        ∑ r ∈ J₁₂₃, f_S r * f_T s * apWeightC a q (r * s) := fun s _ =>
      (bp4_sum_three_eq_sum_restrictedConv (w := fun r => f_T s * apWeightC a q (r * s)) hJ23Mem hJ123Mem).trans
        (Finset.sum_congr rfl fun r _ => by ring)
    rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
  have hDivS : DivisorBounded (4 * B₀ + 3) f_S := by
    have h23 := divisorBounded_restrictedConv (I₁ := I₂) (I₂ := I₃) (by linarith) (by linarith) (h1I hL2) (h1I hL3) hDiv2 hDiv3
    have h1J23 : ∀ u ∈ J₂₃, 1 ≤ u := fun u hu => (Finset.mem_Icc.mp hu).1
    have h123 := divisorBounded_restrictedConv (I₁ := I₁) (I₂ := J₂₃) (by linarith) (by linarith) (h1I hL1) h1J23 hDiv1 h23
    exact bp4_divisorBounded_mono (by linarith) h123
  have hDivT : DivisorBounded (4 * B₀ + 3) f_T :=
    bp4_divisorBounded_mono (by linarith) (divisorBounded_restrictedConv (I₁ := I₄) (I₂ := I₅) (by linarith) (by linarith) (h1I hL4) (h1I hL5) hDiv4 hDiv5)
  have hRoughS : RoughSupported (z0Param x) f_S :=
    roughSupported_restrictedConv hRough1 (roughSupported_restrictedConv hRough2 hRough3)
  have hSWS : ∀ j ∈ Finset.range 3, SiegelWalfiszAt (4 * B₀ + 3) C_SW_all ((2 : ℝ) ^ j * (A₁ * A₂ * A₃)) f_S := fun j hj =>
    bp4_siegelWalfiszAt_mono (by linarith) hCSW
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith only [this, hSge1])
      (hSW123 j hj)
  dsimp only [I₁, I₂, I₃, I₄, I₅] at hSumEq
  simp_rw [hSumEq]
  exact bp_bilinear_dyadic_split (a := a) (ε := ε) (A := A) (B₀ := 4 * B₀ + 3)
    (c₁ := c₁) (c₂ := c₂) (C_st := C_st) (x := x) (N_S := A₁ * A₂ * A₃) (N_T := A₄ * A₅)
    (Q₁ := Q₁) (Q₂ := Q₂) (k_S := 3) (k_T := 2) (C_SW := C_SW_all) (f_S := f_S) (f_T := f_T)
    hx16 (by norm_num) le_rfl (by norm_num) (by norm_num) (mul_nonneg (mul_nonneg hA1pos hA2pos) hA3pos) hNT1
    (by linarith only [hProdLo, show (A₁ * A₂ * A₃) * (A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    (by linarith only [hProdHi, show (A₁ * A₂ * A₃) * (A₄ * A₅) = A₁ * A₂ * A₃ * A₄ * A₅ by ring])
    hSlo (by linarith only [hShi, show (0 : ℝ) ≤ bpTop x ε by dsimp [bpTop]; positivity]) hSWS
    (fun N' M' hM' hLo hHi hNlo hNhi hSW => hSmallII N' M' f_S f_T hM' hLo hHi hNlo hNhi hDivS hDivT hRoughS hSW)

lemma bp4_vBounds_good_box_case5_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_st x D E P M N Q₁ Q₂ L₀ U₀ : ℝ}
    {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ}
    {C_SW C_SW_3 C_SW_all : ℝ → ℝ} {f_D f_E f_P f_M f_N : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hB0 : 1 ≤ B₀)
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hDhi : D ≤ U₀) (hEhi : E ≤ U₀) (hPhi : P ≤ U₀)
    (hDEP1 : L₀ ≤ D * E * P) (hDEP2 : D * E * P ≤ U₀)
    (hL0eq : L₀ = x ^ ((1 : ℝ) / 2500))
    (hU0eq : U₀ = bpTop x ε)
    (hProdLo : c₁ * x ≤ D * E * P * M * N) (hProdHi : D * E * P * M * N ≤ c₂ * x)
    (hL0ge100 : x ^ ((1 : ℝ) / 2500) ≤ L₀) (hL0ge300 : x ^ ((1 : ℝ) / 7500) ≤ L₀)
    (h3le300 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7500))
    (hU0pos : 0 < U₀) (h4U0sq : 4 * U₀ ^ 2 ≤ 2 * x) (h4U0le2x : 4 * U₀ ≤ 2 * x)
    (hNTge1 : ∀ N_S N_T : ℝ, 0 < N_S → N_S ≤ U₀ → c₁ * x ≤ N_S * N_T → 1 ≤ N_T)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hDivD : DivisorBounded B₀ f_D) (hDivE : DivisorBounded B₀ f_E) (hDivP : DivisorBounded B₀ f_P)
    (hDivM : DivisorBounded B₀ f_M) (hDivN : DivisorBounded B₀ f_N)
    (hRoughD : RoughSupported (z0Param x) f_D) (hRoughE : RoughSupported (z0Param x) f_E)
    (hRoughP : RoughSupported (z0Param x) f_P)
    (hSWD : x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW D f_D)
    (hSWE : x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E f_E)
    (hSWP : x ^ ((1 : ℝ) / 7500) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P f_P)
    (hCSW3 : ∀ A', 1 < A' → 0 ≤ C_SW_3 A' ∧ C_SW_3 A' ≤ C_SW_all A')
    (hConv3 : ∀ (x N₁ M₁ N' : ℝ) (L₁ U₁ L₂ U₂ : ℕ) (f₁ f₂ : ℕ → ℂ),
      16 ≤ x → 3 ≤ N₁ → 1 ≤ M₁ → 3 ≤ N' →
      x ^ ((1 : ℝ) / 7500) ≤ N₁ → N₁ ≤ 2 * x → M₁ ≤ 2 * x →
      x ^ ((1 : ℝ) / 7500) ≤ N' → N' ≤ 2 * x →
      N₁ * M₁ ≤ 4 * N' →
      ⌊N₁⌋₊ < L₁ → U₁ ≤ ⌊2 * N₁⌋₊ → 1 ≤ L₂ → U₂ ≤ ⌊2 * M₁⌋₊ →
      DivisorBounded B₀ f₁ → DivisorBounded (2 * B₀ + 1) f₂ →
      RoughSupported (z0Param x) f₁ → RoughSupported (z0Param x) f₂ →
      SiegelWalfiszSubintervalAt B₀ C_SW N₁ f₁ →
      SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 N'
        (restrictedConv (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) f₁ f₂))
    (hCallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
      x ^ ((1 : ℝ) / 2500) ≤ N' → N' ≤ 8 * bpTop x ε →
      DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
      RoughSupported (z0Param x) α → SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
        C_st * x / (Real.log x) ^ A) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_D d * f_E e * f_P p * f_M m * f_N n *
              apWeightC a (q₁ * q₂) (d * e * p * m * n)‖ ≤
      12 * C_st * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hDEP1' : x ^ ((1 : ℝ) / 2500) ≤ D * E * P := hL0eq ▸ hDEP1
  have hDEP2' : D * E * P ≤ bpTop x ε := hU0eq ▸ hDEP2
  have hMax300 : x ^ ((1 : ℝ) / 7500) ≤ D ∨ x ^ ((1 : ℝ) / 7500) ≤ E ∨ x ^ ((1 : ℝ) / 7500) ≤ P := by
    by_contra hNone; push Not at hNone
    have h1 : D * E * P < x ^ ((1 : ℝ) / 7500) * x ^ ((1 : ℝ) / 7500) * x ^ ((1 : ℝ) / 7500) :=
      mul_lt_mul'' (mul_lt_mul'' hNone.1 hNone.2.1 (by linarith) (by linarith)) hNone.2.2 (by positivity) (by linarith)
    have h2 : x ^ ((1 : ℝ) / 7500) * x ^ ((1 : ℝ) / 7500) * x ^ ((1 : ℝ) / 7500) = x ^ ((1 : ℝ) / 2500) := by
      rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; norm_num
    linarith only [h1, h2, hL0ge100, hDEP1]
  have hSge1 : 1 ≤ D * E * P := by linarith only [h3le300, hL0ge300, hDEP1]
  have hNT : 1 ≤ M * N := hNTge1 (D * E * P) (M * N) (by positivity) hDEP2
    (by linarith only [hProdLo, show (D * E * P) * (M * N) = D * E * P * M * N by ring])
  have h1I : ∀ {A_s : ℝ} {L U : ℕ}, ⌊A_s⌋₊ < L → ∀ u ∈ Finset.Icc L U, 1 ≤ u :=
    fun hL u hu => by have := (Finset.mem_Icc.mp hu).1; omega
  have hN'props : ∀ j ∈ Finset.range 3,
      x ^ ((1 : ℝ) / 7500) ≤ (2 : ℝ) ^ j * (D * E * P) ∧
      3 ≤ (2 : ℝ) ^ j * (D * E * P) ∧
      (2 : ℝ) ^ j * (D * E * P) ≤ 2 * x ∧
      (1 : ℝ) ≤ (2 : ℝ) ^ j := fun j hj => by
    have hj3 : j < 3 := Finset.mem_range.mp hj
    have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2jLe4 : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ 2 by omega)).trans_eq (by norm_num)
    have h1 : x ^ ((1 : ℝ) / 7500) ≤ (2 : ℝ) ^ j * (D * E * P) :=
      hL0ge300.trans (hDEP1.trans (by nlinarith only [h2jGe1, hSge1]))
    refine ⟨h1, h3le300.trans h1, ?_, h2jGe1⟩
    nlinarith only [h2jLe4, hDEP2, h4U0le2x, hU0pos, hSge1]
  rcases hMax300 with hD300 | hE300 | hP300
  ·
    have hD3 : 3 ≤ D := h3le300.trans hD300
    have hD2x : D ≤ 2 * x := by linarith only [hDhi, h4U0le2x, hU0pos]
    have hM2x : 2 * E * P ≤ 2 * x := by
      have hEP : E * P ≤ U₀ ^ 2 := by nlinarith only [hEhi, hPhi, hEhalf, hP1, hU0pos]
      nlinarith only [hEP, h4U0sq, hU0pos, show 2 * E * P = 2 * (E * P) by ring]
    have hSW3 : ∀ j ∈ Finset.range 3,
        SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (D * E * P))
          (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc 1 ⌊4 * (E * P)⌋₊) f_D
            (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc L_P U_P) f_E f_P)) := by
      intro j hj
      obtain ⟨hN'7500, hN'3, hN'2x, h2jGe1⟩ := hN'props j hj
      have hDivEP : DivisorBounded (2 * B₀ + 1) (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc L_P U_P) f_E f_P) := by
        simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
          divisorBounded_restrictedConv (by linarith) (by linarith) (h1I hLE) (h1I hLP) hDivE hDivP
      exact hConv3 x D (2 * E * P) ((2 : ℝ) ^ j * (D * E * P)) L_D U_D 1 ⌊4 * (E * P)⌋₊ f_D
        (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc L_P U_P) f_E f_P)
        hx16 hD3 (by nlinarith only [hEhalf, hP1]) hN'3 hD300 hD2x hM2x hN'7500 hN'2x
        (by nlinarith only [h2jGe1, hSge1, show D * (2 * E * P) = 2 * (D * E * P) by ring])
        hLD hUD le_rfl (Nat.floor_mono (by linarith)) hDivD hDivEP hRoughD
        (roughSupported_restrictedConv hRoughE hRoughP) (hSWD hD300 hD3 hD2x)
    exact bp4_vBounds_three_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hProdLo hProdHi hDEP1' hDEP2' hNT hSge1 hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
      hCSW3 hDivD hDivE hDivP hDivM hDivN hRoughD hRoughE hRoughP hSW3 hCallII
  ·
    have hE3 : 3 ≤ E := h3le300.trans hE300
    have hE2x : E ≤ 2 * x := by linarith only [hEhi, h4U0le2x, hU0pos]
    have hM2x : 2 * D * P ≤ 2 * x := by
      have hDP : D * P ≤ U₀ ^ 2 := by nlinarith only [hDhi, hPhi, hDhalf, hP1, hU0pos]
      nlinarith only [hDP, h4U0sq, hU0pos, show 2 * D * P = 2 * (D * P) by ring]
    have hPerm : ∀ q : ℕ,
        (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a q (d * e * p * m * n)) =
        ∑ e ∈ Finset.Icc L_E U_E, ∑ d ∈ Finset.Icc L_D U_D, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_E e * f_D d * f_P p * f_M m * f_N n * apWeightC a q (e * d * p * m * n) := fun q => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [show d * e * p * m * n = e * d * p * m * n by ring]; ring
    have hSW3 : ∀ j ∈ Finset.range 3,
        SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (E * D * P))
          (restrictedConv (Finset.Icc L_E U_E) (Finset.Icc 1 ⌊4 * (D * P)⌋₊) f_E
            (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_P U_P) f_D f_P)) := by
      intro j hj
      obtain ⟨hN'7500, hN'3, hN'2x, h2jGe1⟩ := hN'props j hj
      have hEqEDP : (2 : ℝ) ^ j * (E * D * P) = (2 : ℝ) ^ j * (D * E * P) := by ring
      rw [hEqEDP]
      have hDivDP : DivisorBounded (2 * B₀ + 1) (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_P U_P) f_D f_P) := by
        simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
          divisorBounded_restrictedConv (by linarith) (by linarith) (h1I hLD) (h1I hLP) hDivD hDivP
      exact hConv3 x E (2 * D * P) ((2 : ℝ) ^ j * (D * E * P)) L_E U_E 1 ⌊4 * (D * P)⌋₊ f_E
        (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_P U_P) f_D f_P)
        hx16 hE3 (by nlinarith only [hDhalf, hP1]) hN'3 hE300 hE2x hM2x hN'7500 hN'2x
        (by nlinarith only [h2jGe1, hSge1, show E * (2 * D * P) = 2 * (D * E * P) by ring])
        hLE hUE le_rfl (Nat.floor_mono (by linarith)) hDivE hDivDP hRoughE
        (roughSupported_restrictedConv hRoughD hRoughP) (hSWE hE300 hE3 hE2x)
    simp_rw [hPerm]
    exact bp4_vBounds_three_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith only [hProdLo, show E * D * P * M * N = D * E * P * M * N by ring])
      (by linarith only [hProdHi, show E * D * P * M * N = D * E * P * M * N by ring])
      (by linarith only [hDEP1', show E * D * P = D * E * P by ring])
      (by linarith only [hDEP2', show E * D * P = D * E * P by ring])
      hNT (by linarith only [hSge1, show E * D * P = D * E * P by ring])
      hLE hUE hLD hUD hLP hUP hLM hUM hLN hUN
      hCSW3 hDivE hDivD hDivP hDivM hDivN hRoughE hRoughD hRoughP hSW3 hCallII
  ·
    have hP3 : 3 ≤ P := h3le300.trans hP300
    have hP2x : P ≤ 2 * x := by linarith only [hPhi, h4U0le2x, hU0pos]
    have hM2x : 4 * D * E ≤ 2 * x := by
      have hDE : D * E ≤ U₀ ^ 2 := by nlinarith only [hDhi, hEhi, hDhalf, hEhalf, hU0pos]
      nlinarith only [hDE, h4U0sq, hU0pos, show 4 * D * E = 4 * (D * E) by ring]
    have hPerm : ∀ q : ℕ,
        (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a q (d * e * p * m * n)) =
        ∑ p ∈ Finset.Icc L_P U_P, ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            f_P p * f_D d * f_E e * f_M m * f_N n * apWeightC a q (p * d * e * m * n) := fun q => by
      calc
        _ = ∑ d ∈ Finset.Icc L_D U_D, ∑ p ∈ Finset.Icc L_P U_P, ∑ e ∈ Finset.Icc L_E U_E,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_P p * f_D d * f_E e * f_M m * f_N n * apWeightC a q (p * d * e * m * n) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
              rw [show d * e * p * m * n = p * d * e * m * n by ring]; ring
        _ = _ := Finset.sum_comm
    have hSW3 : ∀ j ∈ Finset.range 3,
        SiegelWalfiszSubintervalAt (B₀ + (2 * B₀ + 1) + 1) C_SW_3 ((2 : ℝ) ^ j * (P * D * E))
          (restrictedConv (Finset.Icc L_P U_P) (Finset.Icc 1 ⌊4 * (D * E)⌋₊) f_P
            (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E)) := by
      intro j hj
      obtain ⟨hN'7500, hN'3, hN'2x, h2jGe1⟩ := hN'props j hj
      have hEqPDE : (2 : ℝ) ^ j * (P * D * E) = (2 : ℝ) ^ j * (D * E * P) := by ring
      rw [hEqPDE]
      have hDivDE : DivisorBounded (2 * B₀ + 1) (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E) := by
        simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using
          divisorBounded_restrictedConv (by linarith) (by linarith) (h1I hLD) (h1I hLE) hDivD hDivE
      exact hConv3 x P (4 * D * E) ((2 : ℝ) ^ j * (D * E * P)) L_P U_P 1 ⌊4 * (D * E)⌋₊ f_P
        (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E)
        hx16 hP3 (by nlinarith only [hDhalf, hEhalf]) hN'3 hP300 hP2x hM2x hN'7500 hN'2x
        (by nlinarith only [h2jGe1, hSge1, show P * (4 * D * E) = 4 * (D * E * P) by ring])
        hLP hUP le_rfl (Nat.floor_mono (by nlinarith only [hDhalf, hEhalf])) hDivP hDivDE hRoughP
        (roughSupported_restrictedConv hRoughD hRoughE) (hSWP hP300 hP3 hP2x)
    simp_rw [hPerm]
    exact bp4_vBounds_three_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith only [hProdLo, show P * D * E * M * N = D * E * P * M * N by ring])
      (by linarith only [hProdHi, show P * D * E * M * N = D * E * P * M * N by ring])
      (by linarith only [hDEP1', show P * D * E = D * E * P by ring])
      (by linarith only [hDEP2', show P * D * E = D * E * P by ring])
      hNT (by linarith only [hSge1, show P * D * E = D * E * P by ring])
      hLP hUP hLD hUD hLE hUE hLM hUM hLN hUN
      hCSW3 hDivP hDivD hDivE hDivM hDivN hRoughP hRoughD hRoughE hSW3 hCallII


end
end Conjectures.Goldbach.Maynard11over21.Single
