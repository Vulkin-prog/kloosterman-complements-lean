module

public import KloostermanComplements.PrimeMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the unweighted count at all endpoints by summation by parts -/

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

/-- For decreasing nonnegative multipliers the price of all the
weighted prefixes is at most the initial multiplier. -/
theorem prefix_abel (f g : ℕ → ℝ) (hf : Antitone f) (hn : ∀ i, 0 ≤ f i)
    (hp : ∀ i ≤ N, |∑ j ∈ Icc 1 i, g j| ≤ C) :
    |∑ j ∈ Icc 1 N, f j * g j| ≤ f 0*C := by
  let S (i : ℕ) := ∑ j ∈ Icc 1 i, g j
  let P (i : ℕ) := ∑ j ∈ Icc 1 i, f j*g j
  have hh (i : ℕ) (hi : i ≤ N) : |P i - f i*S i| ≤ (f 0 - f i)*C := by
    induction i with
    | zero => simp [P,S]
    | succ i ih =>
      have h := (Nat.le_succ i).trans hi
      have he : P (i+1) - f (i+1)*S (i+1) =
          P i - f i*S i + (f i-f (i+1))*S i := by
        dsimp only [P,S]
        rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega) g]
        ring
      rw [he]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ i)))]
      exact (add_le_add (ih h) (mul_le_mul_of_nonneg_left (hp _ h)
        (sub_nonneg.mpr (hf (Nat.le_succ i))))).trans_eq (by ring)
  have he := hh N le_rfl
  change |P N| ≤ _
  rw [← sub_add_cancel (P N) (f N*S N)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (hn N)]
  exact (add_le_add he (mul_le_mul_of_nonneg_left (hp N le_rfl) (hn N))).trans_eq (by ring)

def reciprocal (n : ℕ) : ℝ := 1 / log (max (2:ℝ) n)

theorem reciprocal_anti : Antitone reciprocal := by
  intro i j hij
  have hi : 1 < max (2:ℝ) i := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  exact one_div_le_one_div_of_le (log_pos hi)
    (log_le_log (zero_lt_one.trans hi) (max_le_max le_rfl (Nat.cast_le.mpr hij)))

theorem reciprocal_nn (n : ℕ) : 0 ≤ reciprocal n := by
  have : 1 < max (2:ℝ) n := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  exact (one_div_pos.mpr (log_pos this)).le

def hit (a : ℤ) (q n : ℕ) : ℝ :=
  (if (q:ℤ) ∣ (n:ℤ)-a then 1 else 0) - 1/(q.totient:ℝ)

def logHit (a : ℤ) (q n : ℕ) : ℝ :=
  if n.Prime then log n * hit a q n else 0

def thetaError (a : ℤ) (y : ℝ) (q : ℕ) := thetaAP a y q - Chebyshev.theta y/(q.totient:ℝ)

theorem theta_sum (a : ℤ) (q : ℕ) (y : ℝ) :
    thetaError a y q = ∑ n ∈ Icc 1 ⌊y⌋₊, logHit a q n := by
  rw [thetaError,thetaAP,theta_all]
  unfold logHit
  rw [← sum_filter]
  change _ = ∑ n ∈ primes y, log n * hit a q n
  rw [sum_filter,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold hit
  split <;> ring

theorem pi_sum (a : ℤ) (q : ℕ) (y : ℝ) :
    piError a y q = ∑ n ∈ Icc 1 ⌊y⌋₊, reciprocal n * logHit a q n := by
  have hh (n : ℕ) :
      reciprocal n * logHit a q n = if n.Prime then hit a q n else 0 := by
    unfold logHit
    split
    · rename_i hn
      have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn.two_le
      rw [reciprocal,max_eq_right hn',← mul_assoc,one_div,inv_mul_cancel₀
        (log_pos (by linarith : 1 < (n:ℝ))).ne',one_mul]
    · simp
  simp_rw [hh]
  rw [← sum_filter]
  change piError a y q = ∑ n ∈ primes y, hit a q n
  unfold piError piAP hit
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem pi_prefix (hC : 0 ≤ C) (h : ∀ t ∈ Set.Icc 2 X, |thetaError a t q| ≤ C)
    (hu : y ≤ X) (hy : 0 ≤ y) : |piError a y q| ≤ reciprocal 0*C := by
  rw [pi_sum]
  refine prefix_abel _ _ reciprocal_anti reciprocal_nn ?_
  intro n hn
  by_cases hn' : 2 ≤ n
  · have hl : 2 ≤ (n:ℝ) := by exact_mod_cast hn'
    have hh := h n ⟨hl,((Nat.cast_le.mpr hn).trans (Nat.floor_le hy)).trans hu⟩
    rwa [theta_sum,Nat.floor_natCast] at hh
  interval_cases n <;> simpa [logHit] using hC

theorem Uniform.primes (ht : MainTerms) (he : e ≤ 1) (h : Uniform a e (error (thetaAP a))) :
    Uniform a e (piError a) := by
  intro A hA
  obtain ⟨C,hC,h⟩ := h A hA
  have hr : 0 < reciprocal 0 := one_div_pos.mpr (log_pos
    (lt_of_lt_of_le (by norm_num) (le_max_left ..)))
  refine ⟨reciprocal 0 * (C+16),by positivity,?_⟩
  filter_upwards [h,ht,log_cost (A+2) (by norm_num : (0:ℝ) < 0.4),
    eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hx hh hL hx1 hlog
  obtain ⟨V,hV,hv⟩ := hx
  have hp := zero_lt_one.trans_le hx1
  have hl := zero_lt_one.trans_le hlog
  have hq' := (Real.rpow_le_rpow_of_exponent_le hx1 he).trans_eq (Real.rpow_one X)
  let W (q : ℕ) := V q + 4*X^(0.6:ℝ)*(1/(q.totient:ℝ))
  refine ⟨fun q => reciprocal 0 * W q,?_,?_⟩
  · intro q hq
    have hW : 0 ≤ W q := add_nonneg (hV q hq).1 (by positivity)
    refine ⟨mul_nonneg hr.le hW,fun y hy => pi_prefix hW ?_ hy.2 (le_trans (by norm_num) hy.1)⟩
    intro t ht
    obtain ⟨hψ,hθ⟩ := hh t ⟨le_trans (by norm_num) ht.1,ht.2⟩
    have ht' : |t - Chebyshev.theta t| ≤ 4*X^(0.6:ℝ) := by
      refine (abs_sub_le t (Chebyshev.psi t) _).trans ?_
      rw [abs_sub_comm t]
      linarith
    rw [show thetaError a t q = error (thetaAP a) t q +
        (t-Chebyshev.theta t)*(1/(q.totient:ℝ)) by unfold thetaError error;ring]
    refine (abs_add_le ..).trans (add_le_add ((hV q hq).2 _ ht) ?_)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(q.totient:ℝ))]
    exact mul_le_mul_of_nonneg_right ht' (by positivity)
  rw [← mul_sum,mul_assoc (reciprocal 0),mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  dsimp only [W]
  rw [sum_add_distrib,← mul_sum,add_mul,add_div]
  refine add_le_add hv (le_trans (mul_le_mul_of_nonneg_left (costs hlog hq') (by positivity)) ?_)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 16 * (X^(0.6:ℝ) * (log X)^(A+2)) := by rw [Real.rpow_add hl,Real.rpow_two];ring
    _ ≤ 16 * (X^(0.6:ℝ) * X^(0.4:ℝ)) := by gcongr
    _ = 16 * X := by rw [← Real.rpow_add hp]; norm_num

end FixedPrime

end
end
end Complements
