module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (adapted from
   Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSmallTypeII).
   The upstream notices and attributions are retained. -/
public import Conjectures.RoughFactors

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

lemma bp4_vBounds_small_x_le
    {a : ℤ} {A B₀ c₂ X₀ x D E P M N Q₁ Q₂ : ℝ}
    {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ}
    {f_D f_E f_P f_M f_N : ℕ → ℂ} (P_cond : ℕ → ℕ → ℕ → Prop)
    (hA : 0 < A) (hc2 : 0 < c₂) (hx16 : 16 ≤ x) (hxLt : x < X₀)
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hQleX : Q₁ * Q₂ ≤ x)
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hProdHi : D * E * P * M * N ≤ c₂ * x)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hDivD : DivisorBounded B₀ f_D) (hDivE : DivisorBounded B₀ f_E) (hDivP : DivisorBounded B₀ f_P)
    (hDivM : DivisorBounded B₀ f_M) (hDivN : DivisorBounded B₀ f_N) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if P_cond p d n
            then f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * ⌈B₀⌉₊)) * (Real.log X₀) ^ A) * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  have hxPos : 0 < x := by linarith
  have hX0pos : 0 < X₀ := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1leX : Q₁ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₁ ≤ Q₁ * Q₂).trans hQleX
  have hQ2leX : Q₂ ≤ x := (by nlinarith only [hQ1, hQ2] : Q₂ ≤ Q₁ * Q₂).trans hQleX
  have hCardQ : ∀ Q : ℝ, 1 ≤ Q → Q ≤ x →
      (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * X₀ := by
    intro Q hQ hQle
    have hSub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr ((Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by linarith))
    linarith only [h1, hQle, hxLt]
  have hIccCard : ∀ {A_s : ℝ} {L U : ℕ}, 0 ≤ A_s → 1 ≤ L → U ≤ ⌊2 * A_s⌋₊ → ((Finset.Icc L U).card : ℝ) ≤ 2 * A_s :=
    fun hAs hL1 hU => (Nat.cast_le.mpr ((Finset.card_le_card (Finset.Icc_subset_Icc hL1 hU)).trans_eq (by simp [Nat.card_Icc]))).trans
      (Nat.floor_le (by linarith))
  have hFacBd : ∀ {f : ℕ → ℂ} {A_s : ℝ} {u : ℕ}, DivisorBounded B₀ f → 1 ≤ u → (u : ℝ) ≤ 2 * A_s →
      2 * A_s ≤ 32 * c₂ * X₀ → ‖f u‖ ≤ (32 * c₂ * X₀ + 1) ^ k₀ := by
    intro f A_s u hf hu1 huLe h2A
    have hSub : u.divisors ⊆ Finset.Icc 1 u := fun d hd =>
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
        have := (Nat.mem_divisors.mp hd).1; rw [h0, zero_dvd_iff] at this; omega,
        Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
    have hTau : (u.divisors.card : ℝ) ≤ 32 * c₂ * X₀ + 1 :=
      ((by exact_mod_cast (Finset.card_le_card hSub).trans_eq (by simp [Nat.card_Icc]) : (u.divisors.card : ℝ) ≤ (u : ℝ))).trans
        (by linarith only [huLe, h2A])
    have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩)
    calc ‖f u‖ ≤ (u.divisors.card : ℝ) ^ B₀ := hf u hu1
      _ ≤ (u.divisors.card : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (Nat.le_ceil B₀)
      _ = (u.divisors.card : ℝ) ^ k₀ := Real.rpow_natCast _ k₀
      _ ≤ (32 * c₂ * X₀ + 1) ^ k₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k₀
  have h2D : 2 * D ≤ 32 * c₂ * X₀ := by
    have hEP : (1 : ℝ) / 2 ≤ E * P := by nlinarith only [hEhalf, hP1]
    have hMN : (1 : ℝ) / 4 ≤ M * N := by nlinarith only [hMhalf, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (E * P) * (M * N) := by nlinarith only [hEP, hMN]
    have h1 : D ≤ 16 * (D * E * P * M * N) := by
      have h1' : D ≤ 16 * (D * ((E * P) * (M * N))) := by nlinarith only [h4, hDhalf]
      linarith only [h1', show D * ((E * P) * (M * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2E : 2 * E ≤ 32 * c₂ * X₀ := by
    have hDP : (1 : ℝ) / 2 ≤ D * P := by nlinarith only [hDhalf, hP1]
    have hMN : (1 : ℝ) / 4 ≤ M * N := by nlinarith only [hMhalf, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * P) * (M * N) := by nlinarith only [hDP, hMN]
    have h1 : E ≤ 16 * (D * E * P * M * N) := by
      have h1' : E ≤ 16 * (E * ((D * P) * (M * N))) := by nlinarith only [h4, hEhalf]
      linarith only [h1', show E * ((D * P) * (M * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2P : 2 * P ≤ 32 * c₂ * X₀ := by
    have hDE : (1 : ℝ) / 4 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
    have hMN : (1 : ℝ) / 4 ≤ M * N := by nlinarith only [hMhalf, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * E) * (M * N) := by nlinarith only [hDE, hMN]
    have h1 : P ≤ 16 * (D * E * P * M * N) := by
      have h1' : P ≤ 16 * (P * ((D * E) * (M * N))) := by nlinarith only [h4, hP1]
      linarith only [h1', show P * ((D * E) * (M * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2M : 2 * M ≤ 32 * c₂ * X₀ := by
    have hDE : (1 : ℝ) / 4 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
    have hPN : (1 : ℝ) / 2 ≤ P * N := by nlinarith only [hP1, hNhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * E) * (P * N) := by nlinarith only [hDE, hPN]
    have h1 : M ≤ 16 * (D * E * P * M * N) := by
      have h1' : M ≤ 16 * (M * ((D * E) * (P * N))) := by nlinarith only [h4, hMhalf]
      linarith only [h1', show M * ((D * E) * (P * N)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have h2N : 2 * N ≤ 32 * c₂ * X₀ := by
    have hDE : (1 : ℝ) / 4 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
    have hPM : (1 : ℝ) / 2 ≤ P * M := by nlinarith only [hP1, hMhalf]
    have h4 : (1 : ℝ) / 16 ≤ (D * E) * (P * M) := by nlinarith only [hDE, hPM]
    have h1 : N ≤ 16 * (D * E * P * M * N) := by
      have h1' : N ≤ 16 * (N * ((D * E) * (P * M))) := by nlinarith only [h4, hNhalf]
      linarith only [h1', show N * ((D * E) * (P * M)) = D * E * P * M * N by ring]
    nlinarith only [h1, hProdHi, hc2, hxLt]
  have hEachQ : ∀ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∀ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if P_cond p d n
            then f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
        64 * c₂ * x * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by
    intro q₁ hq1 q₂ hq2
    have hq1_1 : 1 ≤ q₁ := first_ge hq1
    have hq2_1 : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1; omega
    have hAp2 : ∀ r, ‖apWeightC a (q₁ * q₂) r‖ ≤ 2 := fun r => by
      have hphi1 : (1 : ℝ) ≤ ((q₁ * q₂).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by nlinarith)
      have h1 := norm_apWeightC_le a (q₁ * q₂) r
      have h2 : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
      have h3 : (if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((r : ℤ) - a) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    have hTerm : ∀ d ∈ Finset.Icc L_D U_D, ∀ e ∈ Finset.Icc L_E U_E, ∀ p ∈ Finset.Icc L_P U_P,
        ∀ m ∈ Finset.Icc L_M U_M, ∀ n ∈ Finset.Icc L_N U_N,
          ‖if P_cond p d n
           then f_D d * f_E e * f_P p * f_M m * f_N n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
          2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by
      intro d hd e he p hp m hm n hn
      split_ifs
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
        have h1 := hFacBd hDivD (by have := (Finset.mem_Icc.mp hd).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hd).2.trans hUD)).trans (Nat.floor_le (by linarith))) h2D
        have h2 := hFacBd hDivE (by have := (Finset.mem_Icc.mp he).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp he).2.trans hUE)).trans (Nat.floor_le (by linarith))) h2E
        have h3 := hFacBd hDivP (by have := (Finset.mem_Icc.mp hp).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hUP)).trans (Nat.floor_le (by linarith))) h2P
        have h4 := hFacBd hDivM (by have := (Finset.mem_Icc.mp hm).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hm).2.trans hUM)).trans (Nat.floor_le (by linarith))) h2M
        have h5 := hFacBd hDivN (by have := (Finset.mem_Icc.mp hn).1; omega)
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hn).2.trans hUN)).trans (Nat.floor_le (by linarith))) h2N
        have h6 := hAp2 (d * e * p * m * n)
        calc
          _ ≤ ((((((32 * c₂ * X₀ + 1) ^ k₀ * (32 * c₂ * X₀ + 1) ^ k₀) * (32 * c₂ * X₀ + 1) ^ k₀) *
                (32 * c₂ * X₀ + 1) ^ k₀) * (32 * c₂ * X₀ + 1) ^ k₀)) * 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity))
              h5 (norm_nonneg _) (by positivity)) h6 (norm_nonneg _) (by positivity)
          _ = 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by
              rw [mul_comm _ 2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 2; omega
      · simp only [norm_zero]; positivity
    calc
      _ ≤ ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N, (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun e he => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun p hp => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun n hn => hTerm d hd e he p hp m hm n hn)))))
      _ = ((Finset.Icc L_D U_D).card : ℝ) * ((Finset.Icc L_E U_E).card : ℝ) *
          ((Finset.Icc L_P U_P).card : ℝ) * ((Finset.Icc L_M U_M).card : ℝ) *
          ((Finset.Icc L_N U_N).card : ℝ) * (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by simp [mul_assoc]
      _ ≤ (2 * D) * (2 * E) * (2 * P) * (2 * M) * (2 * N) * (2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
          (hIccCard (by linarith) (by omega) hUD) (hIccCard (by linarith) (by omega) hUE) (Nat.cast_nonneg _) (by linarith))
          (hIccCard (by linarith) (by omega) hUP) (Nat.cast_nonneg _) (by positivity))
          (hIccCard (by linarith) (by omega) hUM) (Nat.cast_nonneg _) (by positivity))
          (hIccCard (by linarith) (by omega) hUN) (Nat.cast_nonneg _) (by positivity)
      _ = 64 * (D * E * P * M * N) * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by ring
      _ ≤ 64 * (c₂ * x) * (32 * c₂ * X₀ + 1) ^ (5 * k₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProdHi (by norm_num)) (by positivity)
      _ = 64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀) := by ring
  have hLogPow : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
    Real.rpow_le_rpow hlogPos.le (Real.log_le_log hxPos hxLt.le) hA.le
  have hSumLe : _ ≤ (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) :=
    (Finset.sum_le_sum fun q₁ hq1 => Finset.sum_le_sum fun q₂ hq2 => hEachQ q₁ hq1 q₂ hq2).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (first_X (a := a) hQ1 hQ1leX (by linarith only [hxLt])) (hCardQ Q₂ hQ2 hQ2leX) (Nat.cast_nonneg _) (by positivity))
        (by positivity))
  refine hSumLe.trans ?_
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogPos A)]
  calc
    (2 * X₀) * (2 * X₀) * (64 * c₂ * x * (32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log x) ^ A
        = 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * x * (Real.log x) ^ A := by ring
    _ ≤ 256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * x * (Real.log X₀) ^ A :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = (256 * c₂ * X₀ ^ 2 * (32 * c₂ * X₀ + 1) ^ (5 * k₀) * (Real.log X₀) ^ A) * x := by ring

set_option maxHeartbeats 750000 in
lemma bp4_vBounds_good_box_le
    (hFouvry : PropFouvryHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCSW : ∀ A', 1 < A' → 0 < C_SW A') :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
        (f_D f_E f_P f_M f_N : ℕ → ℂ),
        16 ≤ x →
        Wide x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
        D ≤ bpTop x ε → E ≤ bpTop x ε → P ≤ bpTop x ε →
        x ^ ((1 : ℝ) / 2500) ≤ D * E * P →
        c₁ * x ≤ D * E * P * M * N → D * E * P * M * N ≤ c₂ * x →
        ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ →
        ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
        ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ →
        ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
        ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
        DivisorBounded B₀ f_D → DivisorBounded B₀ f_E → DivisorBounded B₀ f_P →
        DivisorBounded B₀ f_M → DivisorBounded B₀ f_N →
        RoughSupported (z0Param x) f_D → RoughSupported (z0Param x) f_E → RoughSupported (z0Param x) f_P →
        (x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW D f_D) →
        (x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E f_E) →
        (x ^ ((1 : ℝ) / 7500) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P f_P) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_D d * f_E e * f_P p * f_M m * f_N n *
                  apWeightC a (q₁ * q₂) (d * e * p * m * n)‖ ≤
          C_box * x / (Real.log x) ^ A := by

  obtain ⟨C_SW_2, hCSW2pos, hConv2⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7500)
    (B₁ := B₀) (B₂ := B₀) (c₂ := 4) (C_SW₁ := C_SW)
    (by norm_num) (by linarith) (by linarith) (by norm_num) hCSW
  obtain ⟨C_SW_3, hCSW3pos, hConv3⟩ := siegelWalfiszSubinterval_convolve (ε := (1 : ℝ) / 7500)
    (B₁ := B₀) (B₂ := 2 * B₀ + 1) (c₂ := 4) (C_SW₁ := C_SW)
    (by norm_num) (by linarith) (by linarith) (by norm_num) hCSW
  let C_SW_all : ℝ → ℝ := fun A' => max (C_SW A') (max (C_SW_2 A') (C_SW_3 A'))
  obtain ⟨C_st, hCstPos, hSmallII⟩ := bp_smallTypeII hFouvry ha
    (ε := ε) (A := A) (B₀ := 4 * B₀ + 3) (c₁ := c₁) (c₂ := 32 * c₂) C_SW_all
    hε hA (by linarith) hc1 (by linarith)
  let X₀ : ℝ := max 16 (max ((3 : ℝ) ^ (7500 : ℝ)) ((1 / c₁) ^ 2))
  let k₀ : ℕ := ⌈B₀⌉₊
  let C_big : ℝ := 12 * C_st
  let C_small : ℝ :=
    256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := by dsimp [C_big]; positivity
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N f_D f_E f_P f_M f_N
    hx16 hReg hQlo hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivD hDivE hDivP hDivM hDivN
    hRoughD hRoughE hRoughP hSWD hSWE hSWP
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hQleX : Q₁ * Q₂ ≤ x := hQprod11.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 21 ≤ 1 by norm_num))
  let L₀ : ℝ := x ^ ((1 : ℝ) / 2500)
  let U₀ : ℝ := bpTop x ε
  have hU0pos : 0 < U₀ := by dsimp [U₀, bpTop]; positivity
  have hL0ge100 : x ^ ((1 : ℝ) / 2500) ≤ L₀ := le_rfl
  have hL0ge300 : x ^ ((1 : ℝ) / 7500) ≤ L₀ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
  have hL0pos : 0 < L₀ := lt_of_lt_of_le (by positivity) hL0ge100
  have hL0sqLeU0 : L₀ ^ 2 ≤ U₀ := by
    dsimp [L₀,U₀,bpTop]
    rw [← Real.rpow_mul_natCast hxPos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
  by_cases hxBig : X₀ ≤ x
  · have h3le300 : (3 : ℝ) ≤ x ^ ((1 : ℝ) / 7500) := by
      have h1 : (3 : ℝ) ^ (7500 : ℝ) ≤ x := (le_max_left _ _).trans ((le_max_right 16 _).trans hxBig)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 7500)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h2
      simpa only [show (7500 : ℝ) * ((1 : ℝ) / 7500) = 1 by norm_num, Real.rpow_one] using h2
    have h4U0sq : 4 * U₀ ^ 2 ≤ 2 * x := by
      have hU0sq : U₀ ^ 2 ≤ x ^ ((1 : ℝ) / 2) := by
        dsimp [U₀, bpTop]
        rw [← Real.rpow_mul_natCast hxPos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
      have hRt : 2 * x ^ ((1 : ℝ) / 2) ≤ x := by
        have h2le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
          have := Real.rpow_le_rpow (by norm_num) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
            rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith only [this, h16]
        calc
          2 * x ^ ((1 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = x := by rw [← Real.rpow_add hxPos]; norm_num
      linarith only [hU0sq, hRt]
    have h4U0le2x : 4 * U₀ ≤ 2 * x := by
      have hU01 : 1 ≤ U₀ := Real.one_le_rpow (by linarith only [hx16]) (by norm_num)
      nlinarith only [h4U0sq, hU01]
    have hNTge1 : ∀ N_S N_T : ℝ, 0 < N_S → N_S ≤ U₀ → c₁ * x ≤ N_S * N_T → 1 ≤ N_T := by
      intro N_S N_T hNSpos hNSle hProd
      have h1 : (1 / c₁) ^ 2 ≤ x := (le_max_right _ _).trans ((le_max_right 16 _).trans hxBig)
      have hc1Rt : 1 ≤ c₁ * x ^ ((1 : ℝ) / 2) := by
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        simp only [show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h2
        calc (1 : ℝ) = c₁ * (1 / c₁) := by field_simp [hc1.ne']
          _ ≤ c₁ * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 hc1.le
      have hU0leRt : U₀ ≤ x ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)
      have hU0leC : U₀ ≤ c₁ * x := by
        calc
          U₀ ≤ x ^ ((1 : ℝ) / 2) * 1 := by linarith only [hU0leRt]
          _ ≤ x ^ ((1 : ℝ) / 2) * (c₁ * x ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hc1Rt (by positivity)
          _ = c₁ * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) := by ring
          _ = c₁ * x := by rw [← Real.rpow_add hxPos]; norm_num
      nlinarith only [hNSle, hProd, hU0leC, hNSpos]
    have hCallII : ∀ (N' M' : ℝ) (α β : ℕ → ℂ), 1 ≤ M' → c₁ * x ≤ N' * M' → N' * M' ≤ 32 * c₂ * x →
        L₀ ≤ N' → N' ≤ 8 * U₀ →
        DivisorBounded (4 * B₀ + 3) α → DivisorBounded (4 * B₀ + 3) β →
        RoughSupported (z0Param x) α → SiegelWalfiszAt (4 * B₀ + 3) C_SW_all N' α →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖bilinearDisc a (q₁ * q₂) M' N' α β‖ ≤
          C_st * x / (Real.log x) ^ A :=
      fun N' M' α β hM' hLo hHi hNlo hNhi hDa hDb hRa hSW =>
        hSmallII x N' M' Q₁ Q₂ hx16 hReg hQlo hM' hLo hHi hNlo hNhi α β hDa hDb hRa hSW
    have hFinBound :
        (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                f_D d * f_E e * f_P p * f_M m * f_N n *
                  apWeightC a (q₁ * q₂) (d * e * p * m * n)‖) ≤
        12 * C_st * x / (Real.log x) ^ A := by
      rcases subproduct_five_cases hDhi hEhi hPhi hDEPlo hL0sqLeU0 hL0pos.le (by linarith) (by linarith) (by linarith)
        with ⟨hD1, hD2⟩ | ⟨hE1, hE2⟩ | ⟨hP1', hP2⟩ | ⟨hDE1, hDE2⟩ | ⟨hDEP1, hDEP2⟩
      ·
        have hD300 : x ^ ((1 : ℝ) / 7500) ≤ D := hL0ge300.trans hD1
        have hD3 : 3 ≤ D := h3le300.trans hD300
        have hD2x : D ≤ 2 * x := by linarith only [hD2, h4U0le2x, hU0pos]
        exact bp4_vBounds_single_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hProdLo hProdHi hD1 hD2 (hNTge1 D (E * P * M * N) (by linarith) hD2 (by linarith only [hProdLo, show D * (E * P * M * N) = D * E * P * M * N by ring]))
          hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN (by linarith)
          (fun A' hA' => ⟨(hCSW A' hA').le, le_max_left _ _⟩)
          hDivD hDivE hDivP hDivM hDivN hRoughD (hSWD hD300 hD3 hD2x) hCallII
      ·
        have hE300 : x ^ ((1 : ℝ) / 7500) ≤ E := hL0ge300.trans hE1
        have hE3 : 3 ≤ E := h3le300.trans hE300
        have hE2x : E ≤ 2 * x := by linarith only [hE2, h4U0le2x, hU0pos]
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
        simp_rw [hPerm]
        exact bp4_vBounds_single_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith only [hProdLo, show E * D * P * M * N = D * E * P * M * N by ring])
          (by linarith only [hProdHi, show E * D * P * M * N = D * E * P * M * N by ring])
          hE1 hE2 (hNTge1 E (D * P * M * N) (by linarith) hE2 (by linarith only [hProdLo, show E * (D * P * M * N) = D * E * P * M * N by ring]))
          hLE hUE hLD hUD hLP hUP hLM hUM hLN hUN (by linarith)
          (fun A' hA' => ⟨(hCSW A' hA').le, le_max_left _ _⟩)
          hDivE hDivD hDivP hDivM hDivN hRoughE (hSWE hE300 hE3 hE2x) hCallII
      ·
        have hP300 : x ^ ((1 : ℝ) / 7500) ≤ P := hL0ge300.trans hP1'
        have hP3 : 3 ≤ P := h3le300.trans hP300
        have hP2x : P ≤ 2 * x := by linarith only [hP2, h4U0le2x, hU0pos]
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
        simp_rw [hPerm]
        exact bp4_vBounds_single_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith only [hProdLo, show P * D * E * M * N = D * E * P * M * N by ring])
          (by linarith only [hProdHi, show P * D * E * M * N = D * E * P * M * N by ring])
          hP1' hP2 (hNTge1 P (D * E * M * N) (by linarith) hP2 (by linarith only [hProdLo, show P * (D * E * M * N) = D * E * P * M * N by ring]))
          hLP hUP hLD hUD hLE hUE hLM hUM hLN hUN (by linarith)
          (fun A' hA' => ⟨(hCSW A' hA').le, le_max_left _ _⟩)
          hDivP hDivD hDivE hDivM hDivN hRoughP (hSWP hP300 hP3 hP2x) hCallII
      ·
        have hMax300 : x ^ ((1 : ℝ) / 7500) ≤ D ∨ x ^ ((1 : ℝ) / 7500) ≤ E := by
          by_contra hNeither; push Not at hNeither
          have h1 : D * E < x ^ ((1 : ℝ) / 7500) * x ^ ((1 : ℝ) / 7500) :=
            mul_lt_mul'' hNeither.1 hNeither.2 (by linarith) (by linarith)
          have h2 : x ^ ((1 : ℝ) / 7500) * x ^ ((1 : ℝ) / 7500) ≤ x ^ ((1 : ℝ) / 2500) := by
            rw [← Real.rpow_add hxPos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith only [h1, h2, hL0ge100, hDE1]
        have hSWDE : ∀ j ∈ Finset.range 2,
            SiegelWalfiszSubintervalAt (2 * B₀ + 1) C_SW_2 ((2 : ℝ) ^ j * (D * E))
              (restrictedConv (Finset.Icc L_D U_D) (Finset.Icc L_E U_E) f_D f_E) := by
          intro j hj
          have hj2 : j < 2 := Finset.mem_range.mp hj
          have h2jGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have h2jLe2 : (2 : ℝ) ^ j ≤ 2 := by
            have : j ≤ 1 := by omega
            exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this).trans_eq (pow_one 2)
          have hDEpos : 0 ≤ D * E := by nlinarith only [hDhalf, hEhalf]
          have hN'ge300 : x ^ ((1 : ℝ) / 7500) ≤ (2 : ℝ) ^ j * (D * E) :=
            hL0ge300.trans (hDE1.trans (by nlinarith only [h2jGe1, hDEpos]))
          have hN'ge3 : 3 ≤ (2 : ℝ) ^ j * (D * E) := h3le300.trans hN'ge300
          have hN'le2x : (2 : ℝ) ^ j * (D * E) ≤ 2 * x := by nlinarith only [h2jLe2, hDE2, h4U0le2x, hU0pos, hDEpos]
          rcases hMax300 with hD300 | hE300
          · have hD3 : 3 ≤ D := h3le300.trans hD300
            have hD2x : D ≤ 2 * x := by linarith only [hDhi, h4U0le2x, hU0pos]
            have h2Ele2x : 2 * E ≤ 2 * x := by linarith only [hEhi, h4U0le2x, hU0pos]
            have h := hConv2 x D (2 * E) ((2 : ℝ) ^ j * (D * E)) L_D U_D L_E U_E f_D f_E
              hx16 hD3 (by linarith) hN'ge3 hD300 hD2x h2Ele2x hN'ge300 hN'le2x
              (by nlinarith only [h2jGe1, hDEpos, show D * (2 * E) = 2 * (D * E) by ring])
              hLD hUD (by omega) (hUE.trans (Nat.floor_mono (by linarith)))
              hDivD hDivE hRoughD hRoughE (hSWD hD300 hD3 hD2x)
            simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using h
          · have hE3 : 3 ≤ E := h3le300.trans hE300
            have hE2x : E ≤ 2 * x := by linarith only [hEhi, h4U0le2x, hU0pos]
            have h2Dle2x : 2 * D ≤ 2 * x := by linarith only [hDhi, h4U0le2x, hU0pos]
            rw [bp4_restrictedConv_comm]
            have h := hConv2 x E (2 * D) ((2 : ℝ) ^ j * (D * E)) L_E U_E L_D U_D f_E f_D
              hx16 hE3 (by linarith) hN'ge3 hE300 hE2x h2Dle2x hN'ge300 hN'le2x
              (by nlinarith only [h2jGe1, hDEpos, show E * (2 * D) = 2 * (D * E) by ring])
              hLE hUE (by omega) (hUD.trans (Nat.floor_mono (by linarith)))
              hDivE hDivD hRoughE hRoughD (hSWE hE300 hE3 hE2x)
            simpa only [show B₀ + B₀ + 1 = 2 * B₀ + 1 by ring] using h
        have hSge1 : 1 ≤ D * E := by linarith only [h3le300, hL0ge300, hDE1]
        exact bp4_vBounds_two_factor_le hx16 hB0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          hProdLo hProdHi hDE1 hDE2
          (hNTge1 (D * E) (P * M * N) (by positivity) hDE2 (by linarith only [hProdLo, show (D * E) * (P * M * N) = D * E * P * M * N by ring]))
          hSge1 hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
          (fun A' _ => ⟨(hCSW2pos A').le, (le_max_left _ _).trans (le_max_right _ _)⟩)
          hDivD hDivE hDivP hDivM hDivN hRoughD hRoughE hSWDE hCallII
      ·
        exact bp4_vBounds_good_box_case5_le hx16 hB0 hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi
          hDEP1 hDEP2 rfl rfl hProdLo hProdHi hL0ge100 hL0ge300 h3le300 hU0pos h4U0sq h4U0le2x hNTge1
          hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivD hDivE hDivP hDivM hDivN
          hRoughD hRoughE hRoughP hSWD hSWE hSWP
          (fun A' _ => ⟨(hCSW3pos A').le, (le_max_right _ _).trans (le_max_right _ _)⟩)
          hConv3 hCallII
    exact hFinBound.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxPos.le) (by positivity))
  ·
    have hSmall := bp4_vBounds_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      (f_D := f_D) (f_E := f_E) (f_P := f_P) (f_M := f_M) (f_N := f_N) (fun _ _ _ => True)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hQ1 hQ2 hQleX
      hDhalf hEhalf hP1 hMhalf hNhalf hProdHi hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
      hDivD hDivE hDivP hDivM hDivN
    simp only [↓reduceIte] at hSmall
    have hCsmLe : 256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    exact hSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (by positivity))


end
end Conjectures.Goldbach.Maynard11over21.Single
