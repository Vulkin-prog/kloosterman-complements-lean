module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (adapted from
   Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveAsymptoticPart2).
   The upstream notices and attributions are retained. -/

public import Conjectures.RoughV
public import Conjectures.RoughSeparation
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveAsymptoticPart2

/- The single-modulus argument in this file is adapted from Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveAsymptoticPart2.
   We need a different range to lower the sifting limit in Lemma 14.1.
   The short factor can run from x^(1/2500) to 8 x^(33/200).
   The loss parameter used in Fouvry's estimate is independent of the width
   parameter in the prime decomposition. -/

@[expose] public section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

def bpZ (x : ℝ) : ℝ := x ^ ((4:ℝ) / 25)
def bpY (x : ℝ) : ℝ := x ^ ((1:ℝ) / 2000)

lemma bp_span {x : ℝ} (hx : 16 ≤ x) :
    x ^ ((1:ℝ)/2500) ≤ bpY x ∧ bpY x ≤ bpZ x ∧ bpZ x ≤ bpTop x 0 ∧ bpZ x ≤ x := by
  have hx1 : 1 ≤ x := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 (show (4:ℝ)/25 ≤ 1 by norm_num)).trans_eq (Real.rpow_one x)

lemma bp_dep {x : ℝ} (hx : 16 ≤ x) (h : 8 ≤ x ^ ((1:ℝ)/10000)) :
    x ^ ((1:ℝ)/2500) ≤ bpY x / 8 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8), bpY]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by linarith) _)).trans ?_
  rw [← Real.rpow_add (by linarith : 0 < x)]
  norm_num

lemma bp_cap {x M D P : ℝ} (hx : 16 ≤ x) (hh : 2048 ≤ x ^ ((1:ℝ)/1000))
    (hm : M ≤ 4 * x ^ ((167:ℝ)/200)) (hd : D ≤ bpY x) (hp : P ≤ bpZ x)
    (hd0 : 0 ≤ D) (hp0 : 0 ≤ P) :
    512 * (M * D * P) * x ^ ((1:ℝ)/1000) ≤ x := by
  have h : 0 < x := by linarith
  have h₁ := mul_le_mul (mul_le_mul hm hd hd0 (by positivity)) hp hp0
    (by unfold bpY; positivity)
  calc
    _ ≤ 512 * (4*x ^ ((167:ℝ)/200) * bpY x * bpZ x) * x ^ ((1:ℝ)/1000) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity)
    _ = 2048 * (x ^ ((167:ℝ)/200) * bpY x * bpZ x * x ^ ((1:ℝ)/1000)) := by ring
    _ ≤ x ^ ((1:ℝ)/1000) * (x ^ ((167:ℝ)/200) * bpY x * bpZ x * x ^ ((1:ℝ)/1000)) :=
      mul_le_mul_of_nonneg_right hh (by unfold bpY bpZ; positivity)
    _ ≤ x := by
      unfold bpZ bpY
      simp only [← Real.rpow_add h]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num : (1:ℝ)/1000 +
        (167/200 + 1/2000 + 4/25 + 1/1000) ≤ 1)).trans_eq (Real.rpow_one x)

lemma bp_min {x M T : ℝ} (hx : 16 ≤ x) (hh : 2048 ≤ x ^ ((1:ℝ)/1000))
    (hm1 : 1 ≤ M) (hm : M ≤ 4 * x ^ ((167:ℝ)/200)) (hmt : x/64 ≤ M*T) :
    bpZ x ≤ T ∧ bpY x * bpZ x ≤ T := by
  have hx1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hy : 1 ≤ bpY x := Real.one_le_rpow hx1 (by norm_num)
  have hz : 0 ≤ bpZ x := by unfold bpZ; positivity
  have hc := bp_cap hx hh hm le_rfl le_rfl (zero_le_one.trans hy) hz
  have hb : 512 * (M * bpY x * bpZ x) ≤ x := le_trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by norm_num))) hc
  have h : bpY x * bpZ x ≤ T := by
    apply le_of_mul_le_mul_left _ (show 0 < M by linarith)
    rw [← mul_assoc]
    linarith
  exact ⟨(le_mul_of_one_le_left hz hy).trans h,h⟩

lemma bp_n {x M D P N : ℝ} (hx : 16 ≤ x) (hh : 2048 ≤ x ^ ((1:ℝ)/1000))
    (hm : M ≤ 4 * x ^ ((167:ℝ)/200)) (hd : D ≤ bpY x) (hp : P ≤ bpZ x)
    (hm1 : 1 ≤ M) (hd1 : 1 ≤ D) (hp1 : 1 ≤ P)
    (hlo : x/512 ≤ M*D*P*N) : x ^ ((1:ℝ)/1000) ≤ N := by
  apply le_of_mul_le_mul_left _ (show 0 < M*D*P by positivity)
  linarith only [hlo, bp_cap hx hh hm hd hp (by linarith) (by linarith),
    mul_assoc (512:ℝ) (M*D*P) (x ^ ((1:ℝ)/1000))]

lemma bp_buchstabAlpha_restrict_props
    {x z₁ y₁ B₀ : ℝ} {C_SW_d C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀) (_hx16 : 16 ≤ x)
    (hCSWdPos : ∀ A', 0 < C_SW_d A') (hCSWle : ∀ A', C_SW_d A' ≤ C_SW A')
    (hSWd : ∀ (N P' : ℝ), 3 ≤ N → x ^ ((1 : ℝ) / 7500) ≤ N → N ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_SW_d N
        (fun d => if IsRoughGt (z0Param x) d ∧ IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0)) :
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    DivisorBounded B₀ α_d ∧
    RoughSupported (z0Param x) α_d ∧
    (∀ (D P' : ℝ), x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if IsRoughGe P' d then α_d d else 0)) := by
  intro α_d
  refine ⟨?_, ?_, ?_⟩
  · intro d hd1
    have hdDiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
    dsimp [α_d]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_buchstabAlpha_le_one _ _ d).trans (Real.one_le_rpow hdDiv1 (by linarith only [hB0]))
    · rw [norm_zero]; positivity
  · intro d hne
    dsimp [α_d] at hne
    split_ifs at hne with hI
    · dsimp [buchstabAlpha] at hne
      split_ifs at hne with hcond
      · intro p hp hpd
        exact (hcond.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).1
      · simp at hne
    · exact (hne rfl).elim
  · intro D P' hD300 hD3 hD2x
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWd D P' hD3 hD300 hD2x) 1 ⌊y₁⌋₊
    have h2 := siegelWalfiszSubinterval_mono_B0 hB0 (fun A' _ => (hCSWdPos A').le) (by linarith only [hD3]) h1
    have hFunEq : (fun d : ℕ => if IsRoughGe P' d then α_d d else 0) =
        (fun d : ℕ => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then
          (if IsRoughGt (z0Param x) d ∧ IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0) := by
      funext d; dsimp [α_d]
      by_cases hI : d ∈ Finset.Icc 1 ⌊y₁⌋₊
      · by_cases hP' : IsRoughGe P' d
        · by_cases hZ0 : IsRoughGt (z0Param x) d
          · simp [hI, hP', hZ0]
          · simp only [hI, hP', hZ0, false_and, ↓reduceIte]
            have hZero : buchstabAlpha (z0Param x) z₁ d = 0 := by
              dsimp [buchstabAlpha]; split_ifs with hc
              · exfalso; apply hZ0; intro p hp hpd
                exact (hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := hc.1; omega⟩)).1
              · rfl
            simp [hZero]
        · simp [hI, hP']
      · simp [hI]
    rw [hFunEq]
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h2 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCSWle A') (by linarith only [hD3])) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hD3])) A'))



lemma bp_prime_restrict_props
    {x B₀ : ℝ} {L_p U_p : ℕ} {C_SW_p C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀)
    (hCSWpPos : ∀ A', 0 < C_SW_p A') (hCSWle : ∀ A', C_SW_p A' ≤ C_SW A')
    (hSWp : ∀ (N : ℝ), 3 ≤ N → x ^ ((1 : ℝ) / 7500) ≤ N → N ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_SW_p N (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0)) :
    let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0
    DivisorBounded B₀ π_p ∧
    RoughSupported (z0Param x) π_p ∧
    (∀ P : ℝ, x ^ ((1 : ℝ) / 7500) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) := by
  intro π_p
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1
    have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
    dsimp [π_p]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by linarith only [hB0])
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity
  · intro p hne
    dsimp [π_p] at hne
    split_ifs at hne with hI hPr
    · intro q hq hqp; rw [(Nat.prime_dvd_prime_iff_eq hq hPr.1).mp hqp]; exact hPr.2
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · intro P hP300 hP3 hP2x
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWp P hP3 hP300 hP2x) L_p U_p
    have h2 := siegelWalfiszSubinterval_mono_B0 hB0 (fun A' _ => (hCSWpPos A').le) (by linarith only [hP3]) h1
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h2 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCSWle A') (by linarith only [hP3])) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hP3])) A'))



lemma bp_one1_restrict_props {x B₀ : ℝ} {C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀)
    (hCSWPos : ∀ A', 0 < C_SW A') :
    let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
    DivisorBounded B₀ one1 ∧
    RoughSupported (z0Param x) one1 ∧
    (∀ (E : ℝ), x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW E one1) ∧
    (∀ (D P' : ℝ), x ^ ((1 : ℝ) / 7500) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if IsRoughGe P' d then one1 d else 0)) := by
  intro one1
  have hDiv : DivisorBounded B₀ one1 := fun u hu => by
    have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩
    dsimp [one1]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by linarith only [hB0])
    · rw [norm_zero]; positivity
  have hRough : RoughSupported (z0Param x) one1 := fun u hu => by
    have hu1 : u = 1 := by by_contra h; exact hu (by simp only [one1, h, ↓reduceIte])
    subst hu1; intro q hq hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
  have hSW : ∀ (E : ℝ), x ^ ((1 : ℝ) / 7500) ≤ E → 3 ≤ E → E ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW E one1 := fun E _ hE3 _ => by
    intro A' _ L' U' hL' _ d q _ _ b _
    have hZero : (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), one1 n * apWeightC b q n) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have h1 : 1 < n := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have : 3 ≤ ⌊E⌋₊ := Nat.le_floor (by simpa only [Nat.cast_ofNat] using hE3); omega
        simp [one1, show n ≠ 1 by omega]
    rw [hZero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (hCSWPos A').le (by linarith only [hE3])) (by positivity))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hE3])) A')
  refine ⟨hDiv, hRough, hSW, fun D P' hD300 hD3 hD2x => ?_⟩
  have hEq : (fun d => if IsRoughGe P' d then one1 d else 0) = one1 := by
    funext d; dsimp [one1]; by_cases hd1 : d = 1
    · subst hd1
      have hR : IsRoughGe P' 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
      simp [hR]
    · simp [hd1]
  rw [hEq]; exact hSW D hD300 hD3 hD2x
end
end Conjectures.Goldbach.Maynard11over21.Single
