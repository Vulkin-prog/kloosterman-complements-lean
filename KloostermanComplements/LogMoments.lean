module

public import KloostermanComplements.FactorBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed divisor moments for both levels of the product -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
open FreeNumerator (Segment Logs phase)

open FreeNumerator.Conduct (twistI chare chare_nn fixed_band in_window)
open DirichletCharacter
variable {s : Finset ℕ} {χ : DC q} {ψ : DC d}
    {E L₀ D₁ R₁ x y t : ℝ} {K₀ B₀ A₀ v₀ j₀ : ℕ}

structure LogBox (X Z : ℝ) : Prop where
  logs : Logs X Z
  large : 2 ≤ X
  big : 1 ≤ log X

def toll (k : ℕ) : ℕ := 5 + 2^(4*k+2)

variable (H₀ : LogBox X Z)
include H₀

theorem LogBox.moment (hU : 0 ≤ U) (hu : U ≤ X) (k : ℕ) :
    ∑ i ∈ box U, tau i^k ≤ U*Z^(1+2^k : ℕ) := by
  refine le_trans (b := ∑ i ∈ Ioc 0 ⌊2*U⌋₊, (i.divisors.card:ℝ)^k)
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _)) ?_
  have hp := H₀.logs.xp
  have he := Real.log_le_log hp (by linarith : X ≤ 2*X)
  have hc : 3*log X ≤ Z := by linarith [H₀.logs.log,H₀.big]
  have hb : (2:ℝ) ≤ Z := le_trans (by norm_num) H₀.logs.big
  have h₀ := H₀.big
  have hz := H₀.logs.pos
  refine (Sampling.Moments.truncated (by positivity) H₀.large h₀
    (by linarith : 2*U ≤ 2*X) k).trans ?_
  rw [pow_add,pow_one,← mul_assoc,mul_comm U Z]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb hU)
    (pow_le_pow_left₀ (by linarith) hc _) (by positivity) (by positivity)

theorem LogBox.major (hU : 0 ≤ U) (hu : U ≤ X) (hj : j ≤ 4*k+2)
    {w : ℕ → ℝ} (h : ∀ i ∈ box U, w i ≤ Z^4*tau i^j) :
    ∑ i ∈ box U, w i ≤ U*Z^(toll k) := by
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (H₀.moment hU hu j) (by positivity)).trans ?_
  rw [mul_left_comm,← pow_add]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H₀.logs.one ?_) hU
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  unfold toll
  omega

theorem LogBox.tau_sum (hU : 0 ≤ U) (hu : U ≤ X) (k : ℕ) :
    ∑ i ∈ box U, tau i^k ≤ U*Z^(toll k) := by
  refine H₀.major hU hu (j := k) (by omega) fun i _ =>
    le_mul_of_one_le_left (by unfold tau; positivity) (one_le_pow₀ H₀.logs.one)

theorem LogBox.twist (hU : 0 ≤ U) (hu : U ≤ X) (hf : Mild C k U u)
    (hc : C ≤ Z) (χ : DC q) : ‖twistI u (box U) χ‖ ≤ U*Z^(toll k) := by
  refine (norm_sum_le ..).trans (H₀.major hU hu (j := k) (by omega) fun i hi => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    ((hf i hi).trans (mul_le_mul_of_nonneg_right (hc.trans (by
      simpa using pow_le_pow_right₀ H₀.logs.one (by decide : 1 ≤ 4))) (by unfold tau; positivity)))

theorem LogBox.single (hU : 0 ≤ U) (hu : U ≤ X) (hf : Mild C k U u)
    (hC : 1 ≤ C) (hc : C ≤ Z) : l2 (box U) u ^ 2 ≤ U*Z^(toll k) := by
  rw [l2,Real.sq_sqrt (by positivity)]
  refine H₀.major hU hu (j := k*2) (by omega) fun i hi => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans hC) hc 2).trans
    (pow_le_pow_right₀ H₀.logs.one (by decide))) (by unfold tau; positivity)

theorem LogBox.product (hM : 0 ≤ M) (hm : M ≤ X) (hu : Mild C k U u)
    (hv : Mild C k V v) (hC : 1 ≤ C) (hc : C ≤ Z) :
    l2 (box M) (productSeq U V u v) ^ 2 ≤ M*Z^(toll k) := by
  rw [l2,Real.sq_sqrt (by positivity)]
  refine H₀.major hM hm (j := (2*k+1)*2) (by omega) fun i hi => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (product_mild hu hv hC (in_box hi)) 2).trans ?_
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hC) hc 4)
    (by unfold tau; positivity)

end Central

end
end
end Complements
