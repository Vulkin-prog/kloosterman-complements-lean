module

public import KloostermanComplements.PrimeErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the reduced-class average in the prime sums -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FixedPrime
open Filter
open scoped ArithmeticFunction BigOperators

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

def unitTheta (x : ℝ) (q : ℕ) :=
  ∑ p ∈ (primes x).filter (fun p => p.Coprime q), log p
def unitPsi (x : ℝ) (q : ℕ) :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Coprime q), Λ n

def centred (F G : ℝ → ℕ → ℝ) (x : ℝ) (q : ℕ) :=
  F x q - 1/(q.totient:ℝ)*G x q

theorem unitTheta_mangoldt (x : ℝ) (q : ℕ) : unitTheta x q =
    ∑ p ∈ (primes x).filter (fun p => p.Coprime q), Λ p := by
  refine sum_congr rfl fun p hp => ?_
  exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp (mem_filter.mp hp).1).2).symm

theorem unitTheta_le (x : ℝ) (q : ℕ) : unitTheta x q ≤ unitPsi x q := by
  rw [unitTheta_mangoldt]
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n : ℕ => n.Coprime q) (filter_subset _ _))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem unitPsi_le (x : ℝ) (q : ℕ) : unitPsi x q ≤ Chebyshev.psi x := by
  rw [psi_all]
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem unitTheta_lower (x : ℝ) (hq : 0 < q) :
    Chebyshev.theta x - log q ≤ unitTheta x q := by
  rw [sub_le_comm,theta_all,unitTheta_mangoldt]
  have h : (∑ p ∈ primes x, log p) = ∑ p ∈ primes x, Λ p :=
    sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  rw [h,← sum_sdiff_eq_sub (filter_subset _ _),← ArithmeticFunction.vonMangoldt_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro p hp
  obtain ⟨hp,hq'⟩ := mem_sdiff.mp hp
  have hn : ¬p.Coprime q := fun hh => hq' (mem_filter.mpr ⟨hp,hh⟩)
  exact Nat.mem_divisors.mpr ⟨by
    by_contra hd
    exact hn ((mem_filter.mp hp).2.coprime_iff_not_dvd.mpr hd), hq.ne'⟩

/-- Global inputs used only to replace the centre of the progression sums. -/
def MainTerms : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ y ∈ Set.Icc 1 X,
    |Chebyshev.psi y - y| ≤ 2*X^(0.6:ℝ) ∧
    |Chebyshev.psi y - Chebyshev.theta y| ≤ 2*X^(0.6:ℝ)

def IsUnitMean (G : ℝ → ℕ → ℝ) : Prop :=
  ∀ x q, unitTheta x q ≤ G x q ∧ G x q ≤ Chebyshev.psi x

theorem theta_mean : IsUnitMean unitTheta :=
  fun x q => ⟨le_rfl,(unitTheta_le x q).trans (unitPsi_le x q)⟩

theorem psi_mean : IsUnitMean unitPsi :=
  fun x q => ⟨unitTheta_le x q,unitPsi_le x q⟩

theorem mean_correct (ht : MainTerms) (hg : IsUnitMean G) :
    ∀ᶠ X : ℝ in atTop, ∀ q ∈ EHWindow.moduli X,
      |G X q - X| ≤ 5*X^(0.6:ℝ) := by
  filter_upwards [ht,eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 0.6)).bound
      (show (0:ℝ) < 1 by norm_num)] with X hh hx hl q hq
  have hp := zero_lt_one.trans_le hx
  obtain ⟨hq0,hqx⟩ := EHWindow.mem_moduli.mp hq
  have hql : log q ≤ X^(0.6:ℝ) := by
    refine (log_le_log (by positivity) hqx).trans ?_
    simpa only [Real.rpow_one,one_mul,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] using hl
  obtain ⟨hb,hc⟩ := hh X ⟨hx,le_rfl⟩
  obtain ⟨hl,hu⟩ := hg X q
  have hd := (unitTheta_lower X hq0).trans hl
  rw [abs_le] at hb hc ⊢
  constructor <;> linarith

theorem change_centre (F G : ℝ → ℕ → ℝ) (hh : |G X q - X| ≤ D) :
    |error F X q| ≤ |centred F G X q| + D * (1/(q.totient:ℝ)) := by
  rw [show error F X q = centred F G X q + (G X q - X)*(1/(q.totient:ℝ)) by
    unfold error centred;ring]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(q.totient:ℝ))]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem log_cost (A : ℝ) (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, (log X)^A ≤ X^b := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop A hb).bound (show (0:ℝ) < 1 by norm_num)]
    with X hx h
  simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (log_nonneg hx) _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] using h

theorem FixedEnd.continuous (ht : MainTerms) (hg : IsUnitMean G) (hb : b ≤ 1)
    (h : FixedEnd a b (centred F G)) : FixedEnd a b (error F) := by
  intro A hA
  obtain ⟨C,hC,h⟩ := h A hA
  refine ⟨C+20,by positivity,?_⟩
  filter_upwards [h,mean_correct ht hg,log_cost (A+2) (by norm_num : (0:ℝ) < 0.4),
    eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hx hh hL hx2 hlog Q hq hu
  have hx1 : 1 ≤ X := by linarith
  have hp := zero_lt_one.trans_le hx1
  have hl := zero_lt_one.trans_le hlog
  have hq' := hu.trans ((Real.rpow_le_rpow_of_exponent_le hx1 hb).trans_eq (Real.rpow_one X))
  refine (sum_le_sum (fun q hq => change_centre F G (hh q (classes_sub hq' hq)))).trans ?_
  rw [sum_add_distrib,← mul_sum,add_mul,add_div]
  refine add_le_add (hx Q hq hu) (le_trans
    (mul_le_mul_of_nonneg_left (costs hlog hq') (by positivity)) ?_)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 20 * (X^(0.6:ℝ) * (log X)^(A+2)) := by
      rw [Real.rpow_add hl,Real.rpow_two]; ring
    _ ≤ 20 * (X^(0.6:ℝ) * X^(0.4:ℝ)) := by gcongr
    _ = 20 * X := by rw [← Real.rpow_add hp]; norm_num

end FixedPrime

end
end
end Complements
