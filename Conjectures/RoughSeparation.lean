module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (adapted from
   Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSieveAsymptoticPart2).
   The upstream notices and attributions are retained. -/
public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSeparation

/- The single-modulus argument in this file is adapted from Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleSieveAsymptoticPart2.
   We need a different range to lower the sifting limit in Lemma 14.1.
   The short factor can run from x^(1/2500) to 8 x^(33/200).
   The loss parameter used in Fouvry's estimate is independent of the width
   parameter in the prime decomposition. -/

@[expose] public section

-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveAsymptoticPart2
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma bp_sep_prod2_Icc_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 4) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_box : ℝ) (L U : ℕ) (f : ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → x ^ ((1 : ℝ) / 1000) ≤ B_sc → A_sc * B_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ‖f u v‖ ≤ ((u * v).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, f u v * apWeightC a (q₁ * q₂) (u * v)‖ ≤
            C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
              if u * v ∈ Finset.Icc L U then f u v * apWeightC a (q₁ * q₂) (u * v) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := sg_separation_monomial_apC (r := 2) B₀ 64 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 1000) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_box L U f hx hQ1 hQ2 hQ34 hA1 hB10 hProd hL1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hB1 : 1 ≤ B_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hB10
  let N : Fin 2 → ℝ := ![A_sc, B_sc]
  let cUp : MonomialConstraint 2 := ⟨![1, 1], (U : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 2 := ⟨![-1, -1], ((L : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 2) := [cUp, cLo]
  let α : (Fin 2 → ℕ) → ℂ := fun n => f (n 0) (n 1)
  have hN1 : ∀ i : Fin 2, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 2, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_two] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 64 := by
    have h1 : cUp.sepWidth ≤ 32 := by dsimp [MonomialConstraint.sepWidth, cUp]; simp [Fin.sum_univ_two]; norm_num
    have h2 : cLo.sepWidth ≤ 32 := by dsimp [MonomialConstraint.sepWidth, cLo]; simp [Fin.sum_univ_two]; norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ B_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hB10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 2, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_two] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0) (n 1) (Fintype.mem_piFinset.mp hn 1)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 ∈ Finset.Icc L U := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 ≤ U := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ n 0 * n 1 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_neg_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos h0pos h1pos) (by exact_mod_cast hL1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
        if u * v ∈ Finset.Icc L U then f u v * apWeightC a q (u * v) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 2, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
      { toFun := fun t => ![t.1, t.2], invFun := fun n => (n 0, n 1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
        if u * v ∈ Finset.Icc L U then f u v * apWeightC a q (u * v) else 0) =
        ∑ t ∈ dyadicIoc A_sc ×ˢ dyadicIoc B_sc,
          if t.1 * t.2 ∈ Finset.Icc L U then f t.1 t.2 * apWeightC a q (t.1 * t.2) else 0 := by rw [Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn; exact ⟨e.symm n, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht; exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 2, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 2 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 2 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 2, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 2, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 2, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), f u v * apWeightC a q (u * v) := fun q => by
      let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
        { toFun := fun t => ![t.1, t.2], invFun := fun n => (n 0, n 1),
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), f u v * apWeightC a q (u * v)) =
          ∑ t ∈ Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1), f t.1 t.2 * apWeightC a q (t.1 * t.2) by rw [Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        exact ⟨e.symm n, Finset.mem_product.mpr ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
          by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩, e.apply_symm_apply n⟩
      · intro t _; simp [e, α, Fin.prod_univ_two]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
  have hCardG : (((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (2 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 2 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 2
      _ = (Real.log x) ^ (2 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 2, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (2 * C_K) * (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (2 : ℝ) * (C_K : ℝ) = ((2 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (2 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

lemma bp_sep_prod3_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 6) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_sc C_box y_lo : ℝ) (L U : ℕ) (checkY dropFirst : Bool) (f : ℕ → ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → 1 ≤ B_sc → x ^ ((1 : ℝ) / 1000) ≤ C_sc → A_sc * B_sc * C_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (checkY = true → 0 < y_lo ∧ x ^ ((1 : ℝ) / 7500) ≤ max A_sc B_sc) →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ∀ w ∈ dyadicIoc C_sc,
          ‖f u v w‖ ≤ ((u * v * w).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ C₁ C₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ⌊C_sc⌋₊ < C₁ → C₂ ≤ ⌊2 * C_sc⌋₊ →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, ∑ w ∈ Finset.Icc C₁ C₂,
                f u v w * apWeightC a (q₁ * q₂) (u * v * w)‖ ≤
            C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
              if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
                 (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
              then f u v w * apWeightC a (q₁ * q₂) (u * v * w) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := sg_separation_monomial_apC (r := 3) B₀ 120 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7500) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7500)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_sc C_box y_lo L U checkY dropFirst f hx hQ1 hQ2 hQ34 hA1 hB1 hC10 hProd hL1 hCboxNn hCheckY hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hC1 : 1 ≤ C_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hC10
  have hKle300 : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 7500) :=
    (Nat.floor_le (by positivity)).trans (hx₂ x ((le_max_right _ _).trans hx))
  have hKleC : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ C_sc :=
    hKle300.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hC10)
  let N : Fin 3 → ℝ := ![A_sc, B_sc, C_sc]
  let cUp : MonomialConstraint 3 := ⟨if dropFirst then ![0, 1, 1] else ![1, 1, 1], (U : ℝ), false, 2, by split_ifs <;> norm_num⟩
  let cLo : MonomialConstraint 3 := ⟨if dropFirst then ![0, -1, -1] else ![-1, -1, -1], ((L : ℝ))⁻¹, false, 2, by split_ifs <;> norm_num⟩
  let pivY : Fin 3 := if B_sc ≤ A_sc then 0 else 1
  let cY : MonomialConstraint 3 := ⟨![-1, -1, 0], y_lo⁻¹, true, pivY, by dsimp [pivY]; split_ifs <;> norm_num⟩
  let constraints : List (MonomialConstraint 3) := if checkY then [cY, cUp, cLo] else [cUp, cLo]
  let α : (Fin 3 → ℕ) → ℂ := fun n => f (n 0) (n 1) (n 2)
  have hN1 : ∀ i : Fin 3, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 3, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_three] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 120 := by
    have h1 : cUp.sepWidth ≤ 42 := by dsimp [MonomialConstraint.sepWidth, cUp]; split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    have h2 : cLo.sepWidth ≤ 42 := by dsimp [MonomialConstraint.sepWidth, cLo]; split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    have h3 : cY.sepWidth ≤ 32 := by
      dsimp [MonomialConstraint.sepWidth, cY, pivY]
      split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    dsimp [constraints]; split_ifs <;> (simp; omega)
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact hKleC
    · obtain ⟨_, hMax300⟩ := hCheckY rfl
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · dsimp [cY, pivY, N]; split_ifs with hBA
        · exact hKle300.trans ((max_eq_left hBA) ▸ hMax300)
        · exact hKle300.trans ((max_eq_right (le_of_not_ge hBA)) ▸ hMax300)
      · exact hKleC
      · exact hKleC
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_three] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔
      ((if checkY then y_lo < (n 0 : ℝ) * (n 1 : ℝ) else True) ∧
       (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) ∈ Finset.Icc L U) := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have hUp : cUp.holds n ↔ (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) ≤ U := by
      cases dropFirst
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) := by
      cases dropFirst
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_neg_one, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos (mul_pos h0pos h1pos) h2pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos h1pos h2pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, Finset.mem_Icc, hUp, hLo]
      exact and_comm
    · obtain ⟨hyPos, _⟩ := hCheckY rfl
      have hY : cY.holds n ↔ y_lo < (n 0 : ℝ) * (n 1 : ℝ) := by
        dsimp [MonomialConstraint.holds, cY]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
        exact inv_lt_inv₀ (mul_pos h0pos h1pos) hyPos
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
        if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
           (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
        then f u v w * apWeightC a q (u * v * w) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun n => ((n 0, n 1), n 2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
        if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
           (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
        then f u v w * apWeightC a q (u * v * w) else 0) =
        ∑ t ∈ (dyadicIoc A_sc ×ˢ dyadicIoc B_sc) ×ˢ dyadicIoc C_sc,
          if (if checkY then y_lo < (t.1.1 : ℝ) * (t.1.2 : ℝ) else True) ∧
             (if dropFirst then t.1.2 * t.2 else t.1.1 * t.1.2 * t.2) ∈ Finset.Icc L U
          then f t.1.1 t.1.2 t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      exact ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_three, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 3, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), ∑ w ∈ Finset.Icc (lo 2) (hi 2),
          f u v w * apWeightC a q (u * v * w) := fun q => by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun n => ((n 0, n 1), n 2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), ∑ w ∈ Finset.Icc (lo 2) (hi 2),
          f u v w * apWeightC a q (u * v * w)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            f t.1.1 t.1.2 t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) by rw [Finset.sum_product, Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · intro t _; simp [e, α, Fin.prod_univ_three]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
  have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
      _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (3 * C_K) * (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (3 : ℝ) * (C_K : ℝ) = ((3 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]

set_option maxHeartbeats 750000 in
lemma bp_sep_prod4_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 8) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_sc D_sc C_box y_lo : ℝ) (L U : ℕ) (checkY tail2 : Bool) (f : ℕ → ℕ → ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → 1 ≤ B_sc → 1 ≤ C_sc → x ^ ((1 : ℝ) / 1000) ≤ D_sc → A_sc * B_sc * C_sc * D_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (checkY = true → 0 < y_lo ∧ x ^ ((1 : ℝ) / 7500) ≤ max B_sc C_sc) →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ∀ w ∈ dyadicIoc C_sc, ∀ z ∈ dyadicIoc D_sc,
          ‖f u v w z‖ ≤ ((u * v * w * z).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ⌊C_sc⌋₊ < C₁ → C₂ ≤ ⌊2 * C_sc⌋₊ →
          ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
          ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, ∑ w ∈ Finset.Icc C₁ C₂, ∑ z ∈ Finset.Icc D₁ D₂,
                f u v w z * apWeightC a (q₁ * q₂) (u * v * w * z)‖ ≤
            C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) →
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
              if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
                 (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
              then f u v w z * apWeightC a (q₁ * q₂) (u * v * w * z) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := sg_separation_monomial_apC (r := 4) B₀ 150 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 7500) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 7500)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_sc D_sc C_box y_lo L U checkY tail2 f hx hQ1 hQ2 hQ34 hA1 hB1 hC1 hD10 hProd hL1 hCboxNn hCheckY hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hD1 : 1 ≤ D_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hD10
  have hKle300 : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 7500) :=
    (Nat.floor_le (by positivity)).trans (hx₂ x ((le_max_right _ _).trans hx))
  have hKleD : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ D_sc :=
    hKle300.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hD10)
  let N : Fin 4 → ℝ := ![A_sc, B_sc, C_sc, D_sc]
  let cUp : MonomialConstraint 4 := ⟨if tail2 then ![0, 0, 1, 1] else ![0, 1, 1, 1], (U : ℝ), false, 3, by split_ifs <;> norm_num⟩
  let cLo : MonomialConstraint 4 := ⟨if tail2 then ![0, 0, -1, -1] else ![0, -1, -1, -1], ((L : ℝ))⁻¹, false, 3, by split_ifs <;> norm_num⟩
  let pivY : Fin 4 := if C_sc ≤ B_sc then 1 else 2
  let cY : MonomialConstraint 4 := ⟨![0, -1, -1, 0], y_lo⁻¹, true, pivY, by dsimp [pivY]; split_ifs <;> norm_num⟩
  let constraints : List (MonomialConstraint 4) := if checkY then [cY, cUp, cLo] else [cUp, cLo]
  let α : (Fin 4 → ℕ) → ℂ := fun n => f (n 0) (n 1) (n 2) (n 3)
  have hN1 : ∀ i : Fin 4, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 4, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_four] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 150 := by
    have h1 : cUp.sepWidth ≤ 56 := by dsimp [MonomialConstraint.sepWidth, cUp]; split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    have h2 : cLo.sepWidth ≤ 56 := by dsimp [MonomialConstraint.sepWidth, cLo]; split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    have h3 : cY.sepWidth ≤ 32 := by
      dsimp [MonomialConstraint.sepWidth, cY, pivY]
      split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    dsimp [constraints]; split_ifs <;> (simp; omega)
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact hKleD
    · obtain ⟨_, hMax300⟩ := hCheckY rfl
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · dsimp [cY, pivY, N]; split_ifs with hCB
        · exact hKle300.trans ((max_eq_left hCB) ▸ hMax300)
        · exact hKle300.trans ((max_eq_right (le_of_not_ge hCB)) ▸ hMax300)
      · exact hKleD
      · exact hKleD
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_four] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2) (n 3) (Fintype.mem_piFinset.mp hn 3)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔
      ((if checkY then y_lo < (n 1 : ℝ) * (n 2 : ℝ) else True) ∧
       (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) ∈ Finset.Icc L U) := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have h3pos : (0 : ℝ) < (n 3 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 3)).1; exact_mod_cast (show 0 < n 3 by omega)
    have hUp : cUp.holds n ↔ (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) ≤ U := by
      cases tail2
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) := by
      cases tail2
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos (mul_pos h1pos h2pos) h3pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos h2pos h3pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, Finset.mem_Icc, hUp, hLo]
      exact and_comm
    · obtain ⟨hyPos, _⟩ := hCheckY rfl
      have hY : cY.holds n ↔ y_lo < (n 1 : ℝ) * (n 2 : ℝ) := by
        dsimp [MonomialConstraint.holds, cY]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_neg_one, Real.rpow_zero, one_mul, mul_one, ← mul_inv]
        exact inv_lt_inv₀ (mul_pos h1pos h2pos) hyPos
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
        if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
           (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
        then f u v w z * apWeightC a q (u * v * w * z) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2], invFun := fun n => (((n 0, n 1), n 2), n 3),
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
        if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
           (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
        then f u v w z * apWeightC a q (u * v * w * z) else 0) =
        ∑ t ∈ ((dyadicIoc A_sc ×ˢ dyadicIoc B_sc) ×ˢ dyadicIoc C_sc) ×ˢ dyadicIoc D_sc,
          if (if checkY then y_lo < (t.1.1.2 : ℝ) * (t.1.2 : ℝ) else True) ∧
             (if tail2 then t.1.2 * t.2 else t.1.1.2 * t.1.2 * t.2) ∈ Finset.Icc L U
          then f t.1.1.1 t.1.1.2 t.1.2 t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
      obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      exact ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩,
        Fintype.mem_piFinset.mp hn 3⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_four, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 4, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 4, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1),
          ∑ w ∈ Finset.Icc (lo 2) (hi 2), ∑ z ∈ Finset.Icc (lo 3) (hi 3),
            f u v w z * apWeightC a q (u * v * w * z) := fun q => by
      let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2], invFun := fun n => (((n 0, n 1), n 2), n 3),
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1),
          ∑ w ∈ Finset.Icc (lo 2) (hi 2), ∑ z ∈ Finset.Icc (lo 3) (hi 3), f u v w z * apWeightC a q (u * v * w * z)) =
          ∑ t ∈ ((Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ Finset.Icc (lo 3) (hi 3),
            f t.1.1.1 t.1.1.2 t.1.2 t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
        · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
      · intro t _; simp [e, α, Fin.prod_univ_four]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 3)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (firstDyad Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (4 : ℝ) * (C_K : ℝ) = ((4 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]


end
end Conjectures.Goldbach.Maynard11over21.Single
