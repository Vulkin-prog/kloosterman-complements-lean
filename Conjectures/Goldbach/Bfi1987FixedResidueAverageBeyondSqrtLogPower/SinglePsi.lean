module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for this Lean 4.37.1 project by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9 (original module path).
   The upstream notices and attributions are retained. -/
public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleCover

@[expose] public section

-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical

lemma log_smaller (T : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^T ≤ x^c := by
  have h := (isLittleO_log_rpow_rpow_atTop T hc).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx

def totalPsi (a : ℤ) (x Q : ℝ) :=
  ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs), |psiDisc a x q|

variable [band : Band]

lemma prime_power_small (a : ℤ) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ,
      1 ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + Band.radius*21/22) →
      ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
        |thetaDisc a x q - psiDisc a x q| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,x₀,hx₀,h⟩ := sum_abs_thetaDisc_sub_psiDisc_q1q2_le a
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop x₀,log_smaller (A+10) (by norm_num : (0:ℝ)<1/4)]
    with x hx hL
  have hx16 := hx₀.trans hx
  have hxPos : 0 < x := by linarith only [hx16]
  have hl := Real.log_pos (show 1 < x by linarith only [hx16])
  intro Q hQ1 hQ
  have hprod : 1*Q ≤ x ^ ((3:ℝ)/4) := by
    rw [one_mul]
    exact hQ.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hx16]) (by linarith only [Band.small]))
  have he := h x 1 Q hx le_rfl hQ1 hprod
  rw [Nat.floor_one,show Finset.Icc 1 1 = ({1}:Finset ℕ) by simp,
    coprime_one_filter,sum_singleton] at he
  simp only [one_mul] at he
  apply he.trans
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hl A)]
  have he' : (Real.log x)^10 * (Real.log x)^A = (Real.log x)^(A+10) := by
    rw [show (A+10:ℝ) = ((10:ℕ):ℝ) + A by push_cast; ring,Real.rpow_add hl,Real.rpow_natCast]
  calc
    _ = C*x^((3:ℝ)/4)*((Real.log x)^10 * (Real.log x)^A) := by ring
    _ ≤ C*x^((3:ℝ)/4)*x^((1:ℝ)/4) :=
      mul_le_mul_of_nonneg_left (he'.le.trans hL) (by positivity)
    _ = C*x := by rw [mul_assoc,← Real.rpow_add hxPos]; norm_num

end Conjectures.Goldbach.Maynard11over21.Single
