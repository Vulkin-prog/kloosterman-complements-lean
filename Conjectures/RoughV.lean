module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (adapted from
   Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSmallTypeII).
   The upstream notices and attributions are retained. -/
public import Conjectures.RoughCells
public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSmallTypeIIPart2More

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

lemma bp4_vBounds_short_interval_split_eq
    {a : ℤ} {P : ℝ} {L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N J q : ℕ}
    {α β π_p γ ν : ℕ → ℂ} {strictD : Bool}
    (hJge1 : 1 ≤ J) (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊) :
    let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
    let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
    let All := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
    let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d
    let Bad_all := All.filter (fun t =>
      let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
      (IsRoughGe (P_j j) t.1.1.1 ∧ IsRoughGe (P_j j) t.2.2) ∧
      ¬ (condD t.1.2 t.1.1.1 ∧ IsRoughGe (t.1.2 : ℝ) t.2.2))
    (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
      ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
        if (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
        then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
    (∑ j ∈ Finset.range J,
      ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
        ∑ p ∈ Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)),
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            (if IsRoughGe (P_j j) d then α d else 0) * β e * π_p p * γ m *
              (if IsRoughGe (P_j j) n then ν n else 0) * apWeightC a q (d * e * p * m * n)) -
    (∑ t ∈ Bad_all,
      α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
        apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)) := by
  intro step P_j All condD Bad_all
  let F : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ := fun t =>
    α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
      apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)
  let Target := All.filter (fun t => condD t.1.2 t.1.1.1 ∧ IsRoughGe (t.1.2 : ℝ) t.2.2)
  let Good_all := All.filter (fun t =>
    let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
    IsRoughGe (P_j j) t.1.1.1 ∧ IsRoughGe (P_j j) t.2.2)
  have hStepPos : 0 < step := Nat.succ_pos _
  have hTargetEq :
      (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
        ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
          if (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
          then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
      (∑ t ∈ Good_all, F t) - (∑ t ∈ Bad_all, F t) := by
    have hNest :
        (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
            then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
        ∑ t ∈ Target, F t := by
      dsimp [Target, All, F, condD]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_product]
    rw [hNest]
    have hSub : Target ⊆ Good_all := by
      intro t ht
      obtain ⟨htAll, hC1, hC2⟩ := Finset.mem_filter.mp ht
      have hpLo : ⌊P⌋₊ + 1 ≤ t.1.2 := by
        have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp htAll).1).2).1; omega
      have hPjLe : P_j ((t.1.2 - (⌊P⌋₊ + 1)) / step) ≤ (t.1.2 : ℝ) := by
        dsimp [P_j]
        have h1 : ((t.1.2 - (⌊P⌋₊ + 1)) / step) * step ≤ t.1.2 - (⌊P⌋₊ + 1) := Nat.div_mul_le_self _ _
        exact_mod_cast (by omega : ⌊P⌋₊ + ((t.1.2 - (⌊P⌋₊ + 1)) / step) * step + 1 ≤ t.1.2)
      refine Finset.mem_filter.mpr ⟨htAll, fun r hr hrd => ?_, fun r hr hrd => hPjLe.trans (hC2 r hr hrd)⟩
      dsimp [condD] at hC1
      cases strictD
      · simp only [Bool.false_eq_true, ↓reduceIte] at hC1; exact hPjLe.trans (hC1 r hr hrd)
      · simp only [↓reduceIte] at hC1; exact hPjLe.trans (hC1 r hr hrd).le
    have hSdiff : Good_all \ Target = Bad_all := by
      ext t
      rw [Finset.mem_sdiff]
      dsimp only [Good_all, Target, Bad_all]
      simp only [Finset.mem_filter]; tauto
    have hAdd := Finset.sum_sdiff hSub (f := F)
    rw [hSdiff] at hAdd
    exact eq_sub_of_add_eq' hAdd
  have hGoodSplit :
      (∑ t ∈ Good_all, F t) =
      ∑ j ∈ Finset.range J,
        ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
          ∑ p ∈ Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)),
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
              (if IsRoughGe (P_j j) d then α d else 0) * β e * π_p p * γ m *
                (if IsRoughGe (P_j j) n then ν n else 0) * apWeightC a q (d * e * p * m * n) := by
    have hPart : Good_all = (Finset.range J).biUnion (fun j =>
        Good_all.filter (fun t => (t.1.2 - (⌊P⌋₊ + 1)) / step = j)) := by
      ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ht
        refine ⟨(t.1.2 - (⌊P⌋₊ + 1)) / step, ?_, ht, rfl⟩
        have hpI := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).2
        have hpHi : t.1.2 ≤ ⌊2 * P⌋₊ := (Finset.mem_Icc.mp hpI).2.trans hUP
        rw [Nat.div_lt_iff_lt_mul hStepPos]
        have hJstep : ⌊2 * P⌋₊ - ⌊P⌋₊ < J * step := by
          dsimp [step]
          have hdm := Nat.div_add_mod (⌊2 * P⌋₊ - ⌊P⌋₊) J
          have hmod : (⌊2 * P⌋₊ - ⌊P⌋₊) % J < J := Nat.mod_lt _ (by omega)
          nlinarith only [hdm, hmod, hJge1]
        omega
      · rintro ⟨_, _, ht, _⟩; exact ht
    have hDisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
        (fun j => Good_all.filter (fun t => (t.1.2 - (⌊P⌋₊ + 1)) / step = j)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro t hi hj; exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    rw [hPart, Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    let I_Pj := Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step))
    let All_j := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ I_Pj) ×ˢ
      (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
    have hSetEq : Good_all.filter (fun t => (t.1.2 - (⌊P⌋₊ + 1)) / step = j) =
        All_j.filter (fun t => IsRoughGe (P_j j) t.1.1.1 ∧ IsRoughGe (P_j j) t.2.2) := by
      ext t
      simp only [Finset.mem_filter, Good_all, All, All_j, I_Pj, Finset.mem_product, Finset.mem_Icc,
        max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨⟨⟨⟨hd, he⟩, hp1, hp2⟩, hm, hn⟩, hGeD, hGeN⟩, hjeq⟩
        have hdm := Nat.div_add_mod (t.1.2 - (⌊P⌋₊ + 1)) step
        rw [Nat.mul_comm step] at hdm
        have hmod : (t.1.2 - (⌊P⌋₊ + 1)) % step < step := Nat.mod_lt _ hStepPos
        have hSub : t.1.2 - (⌊P⌋₊ + 1) + (⌊P⌋₊ + 1) = t.1.2 := by omega
        rw [hjeq] at hdm hGeD hGeN
        refine ⟨⟨⟨⟨hd, he⟩, ⟨hp1, by omega⟩, ⟨hp2, by rw [Nat.add_mul, one_mul]; omega⟩⟩, hm, hn⟩, hGeD, hGeN⟩
      · rintro ⟨⟨⟨⟨hd, he⟩, ⟨hp1, hpLo⟩, ⟨hp2, hpHi⟩⟩, hm, hn⟩, hGeD, hGeN⟩
        have hjeq : (t.1.2 - (⌊P⌋₊ + 1)) / step = j := by
          have hlo : j * step ≤ t.1.2 - (⌊P⌋₊ + 1) := by omega
          have hhi : t.1.2 - (⌊P⌋₊ + 1) < (j + 1) * step := by omega
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hStepPos).mpr hhi))
            ((Nat.le_div_iff_mul_le hStepPos).mpr hlo)
        refine ⟨⟨⟨⟨⟨hd, he⟩, hp1, hp2⟩, hm, hn⟩, ?_, ?_⟩, hjeq⟩ <;> rwa [hjeq]
    rw [hSetEq, Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    dsimp [F]
    by_cases hD : IsRoughGe (P_j j) d <;> by_cases hN : IsRoughGe (P_j j) n <;> simp [hD, hN]
  rw [hTargetEq, hGoodSplit]

lemma bp4_vBounds_large_x_Pbig_le
    {a : ℤ} {ε A B₀ c₁ c₂ C_bad C_box x D E P M N Q₁ Q₂ : ℝ} {C_SW : ℝ → ℝ}
    {E_J L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ}
    {α β π_p γ ν : ℕ → ℂ} {strictD : Bool}
    (hx16 : 16 ≤ x) (hReg : Wide x ε Q₁ Q₂)
    (hQlo : x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂)
    (h2Q34 : 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4))
    (hDhalf : (1 : ℝ) / 2 ≤ D) (hEhalf : (1 : ℝ) / 2 ≤ E) (hP1 : 1 ≤ P)
    (hMhalf : (1 : ℝ) / 2 ≤ M) (hNhalf : (1 : ℝ) / 2 ≤ N)
    (hDhi : D ≤ bpTop x ε) (hEhi : E ≤ bpTop x ε) (hPhi : P ≤ bpTop x ε)
    (hDEPlo : x ^ ((1 : ℝ) / 2500) ≤ D * E * P)
    (hProdLo : c₁ * x ≤ D * E * P * M * N) (hProdHi : D * E * P * M * N ≤ c₂ * x)
    (hPbig : (2 : ℝ) * (Real.log x) ^ E_J ≤ P)
    (hLD : ⌊D⌋₊ < L_D) (hUD : U_D ≤ ⌊2 * D⌋₊)
    (hLE : ⌊E⌋₊ < L_E) (hUE : U_E ≤ ⌊2 * E⌋₊)
    (hLP : ⌊P⌋₊ < L_P) (hUP : U_P ≤ ⌊2 * P⌋₊)
    (hLM : ⌊M⌋₊ < L_M) (hUM : U_M ≤ ⌊2 * M⌋₊)
    (hLN : ⌊N⌋₊ < L_N) (hUN : U_N ≤ ⌊2 * N⌋₊)
    (hDivα : DivisorBounded B₀ α) (hDivβ : DivisorBounded B₀ β) (hDivπ : DivisorBounded B₀ π_p)
    (hDivγ : DivisorBounded B₀ γ) (hDivν : DivisorBounded B₀ ν)
    (hRoughα : RoughSupported (z0Param x) α) (hRoughβ : RoughSupported (z0Param x) β)
    (hRoughπ : RoughSupported (z0Param x) π_p)
    (hSWα : ∀ P' : ℝ, x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if IsRoughGe P' d then α d else 0))
    (hSWβ : x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β)
    (hSWπ : x ^ ((1 : ℝ) / 7500) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p)
    (hCboxPos : 0 < C_box)
    (hBad : ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
      (α β π_p γ ν : ℕ → ℂ) (strictD : Bool),
      16 ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D * E * P * M * N ≤ c₂ * x → (2 : ℝ) * (Real.log x) ^ E_J ≤ P →
      ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
      DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
      DivisorBounded B₀ γ → DivisorBounded B₀ ν →
      let J : ℕ := ⌊(Real.log x) ^ E_J⌋₊
      let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
      let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
      let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d
      let Bad_all := (((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
        (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)).filter (fun t =>
          let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
          (IsRoughGe (P_j j) t.1.1.1 ∧ IsRoughGe (P_j j) t.2.2) ∧
          ¬ (condD t.1.2 t.1.1.1 ∧ IsRoughGe (t.1.2 : ℝ) t.2.2))
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ t ∈ Bad_all, α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
              apWeightC a (q₁ * q₂) (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)‖ ≤
        C_bad * x / (Real.log x) ^ A)
    (hBox : ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
      (α β π_p γ ν : ℕ → ℂ),
      16 ≤ x → Wide x ε Q₁ Q₂ →
      x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
      (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ E → 1 ≤ P → (1 : ℝ) / 2 ≤ M → (1 : ℝ) / 2 ≤ N →
      D ≤ bpTop x ε → E ≤ bpTop x ε → P ≤ bpTop x ε →
      x ^ ((1 : ℝ) / 2500) ≤ D * E * P →
      c₁ * x ≤ D * E * P * M * N → D * E * P * M * N ≤ c₂ * x →
      ⌊D⌋₊ < L_D → U_D ≤ ⌊2 * D⌋₊ → ⌊E⌋₊ < L_E → U_E ≤ ⌊2 * E⌋₊ →
      ⌊P⌋₊ < L_P → U_P ≤ ⌊2 * P⌋₊ → ⌊M⌋₊ < L_M → U_M ≤ ⌊2 * M⌋₊ →
      ⌊N⌋₊ < L_N → U_N ≤ ⌊2 * N⌋₊ →
      DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
      DivisorBounded B₀ γ → DivisorBounded B₀ ν →
      RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π_p →
      (x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW D α) →
      (x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β) →
      (x ^ ((1 : ℝ) / 7500) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) →
      ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
              α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n)‖ ≤
        C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) :
    ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
          ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
            if (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
            then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0‖ ≤
      (C_bad + C_box) * x / (Real.log x) ^ A := by
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d
  let J : ℕ := ⌊(Real.log x) ^ E_J⌋₊
  let step : ℕ := (⌊2 * P⌋₊ - ⌊P⌋₊) / J + 1
  let P_j : ℕ → ℝ := fun j => ((⌊P⌋₊ + j * step + 1 : ℕ) : ℝ)
  let All := ((Finset.Icc L_D U_D ×ˢ Finset.Icc L_E U_E) ×ˢ Finset.Icc L_P U_P) ×ˢ
    (Finset.Icc L_M U_M ×ˢ Finset.Icc L_N U_N)
  let F : ℕ → ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → ℂ := fun q t =>
    α t.1.1.1 * β t.1.1.2 * π_p t.1.2 * γ t.2.1 * ν t.2.2 *
      apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2.1 * t.2.2)
  let Bad_all := All.filter (fun t =>
    let j := (t.1.2 - (⌊P⌋₊ + 1)) / step
    (IsRoughGe (P_j j) t.1.1.1 ∧ IsRoughGe (P_j j) t.2.2) ∧
    ¬ (condD t.1.2 t.1.1.1 ∧ IsRoughGe (t.1.2 : ℝ) t.2.2))
  have hJge1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hJlePow : (J : ℝ) ≤ (Real.log x) ^ E_J := Nat.floor_le (by positivity)
  let boxSum : ℕ → ℕ → ℂ := fun q j =>
    ∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E,
      ∑ p ∈ Finset.Icc (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)),
        ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
          (if IsRoughGe (P_j j) d then α d else 0) * β e * π_p p * γ m *
            (if IsRoughGe (P_j j) n then ν n else 0) * apWeightC a q (d * e * p * m * n)
  have hSplitEq : ∀ q : ℕ,
      (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
        ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
          if (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
          then α d * β e * π_p p * γ m * ν n * apWeightC a q (d * e * p * m * n) else 0) =
      (∑ j ∈ Finset.range J, boxSum q j) - (∑ t ∈ Bad_all, F q t) := fun q =>
    bp4_vBounds_short_interval_split_eq (a := a) (α := α) (β := β) (π_p := π_p) (γ := γ) (ν := ν)
      (strictD := strictD) hJge1 hLP hUP
  have hBadBd := hBad x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N α β π_p γ ν strictD
    hx16 hQ1 hQ2 h2Q34 hDhalf hEhalf hP1 hMhalf hNhalf hProdHi hPbig
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivα hDivβ hDivπ hDivγ hDivν
  have hEachBox : ∀ j ∈ Finset.range J,
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖boxSum (q₁ * q₂) j‖) ≤
      C_box * x / (Real.log x) ^ (A + (E_J : ℝ)) := by
    intro j _
    have hDivD' : DivisorBounded B₀ (fun d => if IsRoughGe (P_j j) d then α d else 0) := fun d hd => by
      dsimp only; split_ifs
      · exact hDivα d hd
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) B₀
    have hDivN' : DivisorBounded B₀ (fun n => if IsRoughGe (P_j j) n then ν n else 0) := fun n hn => by
      dsimp only; split_ifs
      · exact hDivν n hn
      · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) B₀
    have hRoughD' : RoughSupported (z0Param x) (fun d => if IsRoughGe (P_j j) d then α d else 0) := fun d hd => by
      dsimp only at hd; split_ifs at hd
      · exact hRoughα d hd
      · exact absurd rfl hd
    exact hBox x D E P M N Q₁ Q₂ L_D U_D L_E U_E
      (max L_P (⌊P⌋₊ + j * step + 1)) (min U_P (⌊P⌋₊ + (j + 1) * step)) L_M U_M L_N U_N
      (fun d => if IsRoughGe (P_j j) d then α d else 0) β π_p γ
      (fun n => if IsRoughGe (P_j j) n then ν n else 0)
      hx16 hReg hQlo hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi
      hLD hUD hLE hUE (lt_of_lt_of_le hLP (le_max_left _ _)) ((min_le_left _ _).trans hUP)
      hLM hUM hLN hUN hDivD' hDivβ hDivπ hDivγ hDivN' hRoughD' hRoughβ hRoughπ
      (hSWα (P_j j)) hSWβ hSWπ
  have hGoodSum :
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ j ∈ Finset.range J, boxSum (q₁ * q₂) j‖) ≤
      C_box * x / (Real.log x) ^ A := by
    have hTri : ∀ q₁ q₂ : ℕ, ‖∑ j ∈ Finset.range J, boxSum (q₁ * q₂) j‖ ≤
        ∑ j ∈ Finset.range J, ‖boxSum (q₁ * q₂) j‖ := fun _ _ => norm_sum_le _ _
    have hSwap :
        (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ∑ j ∈ Finset.range J, ‖boxSum (q₁ * q₂) j‖) =
        ∑ j ∈ Finset.range J,
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖boxSum (q₁ * q₂) j‖ := by
      calc
        _ = ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ j ∈ Finset.range J, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖boxSum (q₁ * q₂) j‖ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    calc
      _ ≤ ∑ j ∈ Finset.range J, (C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSwap).trans
          (Finset.sum_le_sum hEachBox)
      _ = (J : ℝ) * (C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) := by simp
      _ ≤ (Real.log x) ^ E_J * (C_box * x / (Real.log x) ^ (A + (E_J : ℝ))) :=
        mul_le_mul_of_nonneg_right hJlePow (div_nonneg (mul_nonneg hCboxPos.le hxPos.le) (Real.rpow_nonneg hlogPos.le _))
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos E_J).ne']
  simp_rw [hSplitEq]
  calc
    _ ≤ (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ j ∈ Finset.range J, boxSum (q₁ * q₂) j‖) +
        (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ t ∈ Bad_all, F (q₁ * q₂) t‖) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => norm_sub_le _ _
    _ ≤ C_box * x / (Real.log x) ^ A + C_bad * x / (Real.log x) ^ A := add_le_add hGoodSum hBadBd
    _ = (C_bad + C_box) * x / (Real.log x) ^ A := by ring

theorem bp_vBounds
    (hFouvry : PropFouvryHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hA : 0 < A) (hB0 : 1 ≤ B₀) (hc1 : 0 < c₁) (hc12 : c₁ ≤ c₂)
    (hCSW : ∀ A', 1 < A' → 0 < C_SW A') :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x D E P M N Q₁ Q₂ : ℝ) (L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N : ℕ)
        (α β π_p γ ν : ℕ → ℂ) (strictD : Bool),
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
        DivisorBounded B₀ α → DivisorBounded B₀ β → DivisorBounded B₀ π_p →
        DivisorBounded B₀ γ → DivisorBounded B₀ ν →
        RoughSupported (z0Param x) α → RoughSupported (z0Param x) β → RoughSupported (z0Param x) π_p →
        (∀ P' : ℝ, x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x →
          SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if IsRoughGe P' d then α d else 0)) →
        (x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW E β) →
        (x ^ ((1 : ℝ) / 7500) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
              ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
                (if (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
                 then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0)‖ ≤
          C * x / (Real.log x) ^ A := by
  let k₀ : ℕ := ⌈B₀⌉₊
  obtain ⟨B_s, hBs⟩ : ∃ B_s : ℕ, B_s = 2 ^ (20 * k₀ + 8) + 2 ^ 8 + 10 := ⟨_, rfl⟩
  obtain ⟨E_J, hEJ⟩ : ∃ E_J : ℕ, E_J = 2 * (⌈A⌉₊ + B_s + 2) := ⟨_, rfl⟩
  obtain ⟨C_bad, hCbadPos, hBad⟩ := sg_h5SmallTypeII_vBounds_bad_set_apC_le a B_s E_J hB0 (by linarith) hA hBs hEJ
  obtain ⟨C_box, hCboxPos, hBox⟩ := bp4_vBounds_good_box_le hFouvry ha hε
    (show 0 < A + (E_J : ℝ) by positivity) hB0 hc1 hc12 hCSW

  have hEv : ∀ᶠ x : ℝ in atTop,
      4 * (Real.log x) ^ E_J ≤ z0Param x ∧ (2 : ℝ) ≤ x ^ ((19 : ℝ) / 84) := by
    have hz := z0Param_eventually_ge_log_rpow ((E_J : ℝ) + 2)
    have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ ((19 : ℝ) / 84) := by
      filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ ((84 : ℝ) / 19))] with x hx
      have h := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 19 / 84)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      simpa only [show (84 : ℝ) / 19 * (19 / 84) = 1 by norm_num, Real.rpow_one] using h
    filter_upwards [hz, h2, eventually_ge_atTop (16 : ℝ)] with x hzx hx2 hx16
    refine ⟨?_, hx2⟩
    have hLogGe2 : 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
      have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have h4le : 4 * (Real.log x) ^ E_J ≤ (Real.log x) ^ ((E_J : ℝ) + 2) := by
      rw [Real.rpow_add (by linarith), Real.rpow_natCast, Real.rpow_two]
      have : (4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hLogGe2]
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (mul_comm _ _)
    have hLe2x : (Real.log x) ^ ((E_J : ℝ) + 2) ≤ (Real.log (2 * x)) ^ ((E_J : ℝ) + 2) :=
      Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) (by linarith)) (by positivity)
    exact (h4le.trans hLe2x).trans hzx
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hEv
  let X₀ : ℝ := max 32 x₁
  let C_big : ℝ := C_bad + C_box
  let C_small : ℝ :=
    256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A + 1
  have hCbigPos : 0 < C_big := by dsimp [C_big]; linarith
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbigPos (le_max_left _ _), ?_⟩
  intro x D E P M N Q₁ Q₂ L_D U_D L_E U_E L_P U_P L_M U_M L_N U_N α β π_p γ ν strictD
    hx16 hReg hQlo hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi
    hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN hDivα hDivβ hDivπ hDivγ hDivν
    hRoughα hRoughβ hRoughπ hSWα hSWβ hSWπ
  have hxPos : 0 < x := by linarith
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQprod11 : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) :=
    (sg_maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let condD : ℕ → ℕ → Prop := fun p d => if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d
  by_cases hxBig : X₀ ≤ x
  · obtain ⟨hZ0pow, hx19⟩ := hx₁ x ((le_max_right 32 x₁).trans hxBig)

    by_cases hPsmall : 2 * P ≤ z0Param x
    · have hZero : ∀ q₁ q₂ : ℕ,
          (∑ d ∈ Finset.Icc L_D U_D, ∑ e ∈ Finset.Icc L_E U_E, ∑ p ∈ Finset.Icc L_P U_P,
            ∑ m ∈ Finset.Icc L_M U_M, ∑ n ∈ Finset.Icc L_N U_N,
              if condD p d ∧ IsRoughGe (p : ℝ) n
              then α d * β e * π_p p * γ m * ν n * apWeightC a (q₁ * q₂) (d * e * p * m * n) else 0) = 0 := by
        intro q₁ q₂
        refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun p hp =>
          Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
        have hp2 : 2 ≤ p := by
          have h1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
          have := (Finset.mem_Icc.mp hp).1; omega
        have hpLe : (p : ℝ) ≤ z0Param x :=
          ((Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hUP)).trans (Nat.floor_le (by linarith))).trans hPsmall
        have hπ0 : π_p p = 0 := by
          by_contra hne
          have hgt := hRoughπ p hne p.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd p)
          have hmf : (p.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.minFac_le (by omega)
          linarith only [hgt, hmf, hpLe]
        split_ifs <;> simp [hπ0]
      dsimp only [condD] at hZero
      simp_rw [hZero, norm_zero, Finset.sum_const_zero]
      exact div_nonneg (mul_nonneg (lt_of_lt_of_le hCbigPos (le_max_left _ _)).le hxPos.le) (by positivity)
    ·
      have hPbig : (2 : ℝ) * (Real.log x) ^ E_J ≤ P := by linarith only [hZ0pow, hPsmall]
      have h2Q34 : 2 * Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) := by
        calc
          2 * Q₁ * Q₂ = 2 * (Q₁ * Q₂) := by ring
          _ ≤ x ^ ((19 : ℝ) / 84) * x ^ ((11 : ℝ) / 21) := mul_le_mul hx19 hQprod11 (by positivity) (by positivity)
          _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hxPos]; norm_num
      have hTot := bp4_vBounds_large_x_Pbig_le (C_SW := C_SW) (E_J := E_J) (strictD := strictD) hx16 hReg hQlo h2Q34
        hDhalf hEhalf hP1 hMhalf hNhalf hDhi hEhi hPhi hDEPlo hProdLo hProdHi hPbig
        hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
        hDivα hDivβ hDivπ hDivγ hDivν hRoughα hRoughβ hRoughπ hSWα hSWβ hSWπ
        hCboxPos hBad hBox
      exact hTot.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C_big C_small) hxPos.le)
          (Real.rpow_nonneg hlogPos.le A))
  ·
    have hQleX : Q₁ * Q₂ ≤ x := hQprod11.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (show (11 : ℝ) / 21 ≤ 1 by norm_num))
    have hSmall := bp4_vBounds_small_x_le (a := a) (A := A) (B₀ := B₀) (c₂ := c₂) (X₀ := X₀)
      (f_D := α) (f_E := β) (f_P := π_p) (f_M := γ) (f_N := ν)
      (fun p d n => (if strictD then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n)
      hA (lt_of_lt_of_le hc1 hc12) hx16 (lt_of_not_ge hxBig) hQ1 hQ2 hQleX
      hDhalf hEhalf hP1 hMhalf hNhalf hProdHi hLD hUD hLE hUE hLP hUP hLM hUM hLN hUN
      hDivα hDivβ hDivπ hDivγ hDivν
    have hCsmLe : 256 * c₂ * X₀ ^ 2 * ((32 * c₂ * X₀ + 1) ^ (5 * k₀)) * (Real.log X₀) ^ A ≤ max C_big C_small := by
      have : C_small ≤ max C_big C_small := le_max_right _ _
      dsimp [C_small] at this; linarith only [this]
    refine (le_of_eq ?_).trans (hSmall.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCsmLe hxPos.le) (Real.rpow_nonneg hlogPos.le A)))
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg norm <|
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim _ _)

end
end Conjectures.Goldbach.Maynard11over21.Single
