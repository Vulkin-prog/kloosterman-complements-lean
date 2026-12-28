module

public import KloostermanComplements.PrimeSignal
public import KloostermanComplements.PrimeMaximal

/-! # Fixed endpoints at the enlarged exponent -/

@[expose] public section
namespace Complements.FixedPrime
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

local instance : Band := workingBand

/-- Level for the two fixed-endpoint estimates, before taking maxima. -/
def fixedLevel : ℝ := 1/2 + narrow*21/22

lemma theta_eq (a : ℤ) (x : ℝ) (q : ℕ) :
    centred (thetaAP a) unitTheta x q = thetaDisc a x q := by
  unfold centred thetaAP unitTheta thetaDisc
  rw [sum_filter,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold apWeightR
  split_ifs <;> ring

lemma psi_eq (a : ℤ) (x : ℝ) (q : ℕ) :
    centred (psiAP a) unitPsi x q = psiDisc a x q := rfl

theorem theta_bound (hp : @SinglePrimeHyp workingBand) (ha : a ≠ 0) :
    FixedEnd a fixedLevel (centred (thetaAP a) unitTheta) := by
  intro A hA
  obtain ⟨C,hC,x₀,_,h⟩ := Conjectures.Goldbach.Maynard11over21.Single.theta_all hp ha hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop x₀] with x hx Q h1 hQ
  simp only [theta_eq]
  exact h x Q hx h1 hQ

theorem psi_bound (hp : @SinglePrimeHyp workingBand) (ha : a ≠ 0) :
    FixedEnd a fixedLevel (centred (psiAP a) unitPsi) := by
  intro A hA
  obtain ⟨C,hC,h⟩ := theta_bound hp ha A hA
  obtain ⟨D,hD,hd⟩ := prime_power_small a A
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,hd] with x hx hd Q h1 hQ
  have ht := hx Q h1 hQ
  simp only [theta_eq] at ht
  simp only [psi_eq]
  calc
    _ ≤ ∑ q ∈ classes a Q, (|thetaDisc a x q| + |thetaDisc a x q - psiDisc a x q|) := by
      refine sum_le_sum fun q _ => ?_
      simpa only [sub_sub_cancel] using abs_sub (thetaDisc a x q) (thetaDisc a x q - psiDisc a x q)
    _ ≤ _ := by
      rw [sum_add_distrib,add_mul,add_div]
      exact add_le_add ht (hd Q h1 hQ)

theorem maximal_range (hp : @SinglePrimeHyp workingBand) (ht : MainTerms)
    (ha : a ≠ 0) (he₀ : 0 ≤ e) (he : e < fixedLevel) :
    Maximal a e (piError a) ∧ Maximal a e (error (psiAP a)) :=
  maximal_of_centred ht (by norm_num [fixedLevel,narrow]) he₀ he
    (theta_bound hp ha) (psi_bound hp ha)

end
end Complements.FixedPrime
