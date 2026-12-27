module

public import KloostermanComplements.PrimeAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real endpoints and bounded initial ranges for the prime sums -/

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

def LocallyBounded (G : ℝ → ℕ → ℝ) : Prop :=
  ∀ T : ℝ, 3 ≤ T → ∃ H : ℝ, 0 ≤ H ∧
    ∀ q : ℕ, 0 < q → ∀ y ∈ Set.Icc 2 T, |G y q| ≤ H

theorem Uniform.maximal (h : Uniform a e G) (he : e ≤ 1) (hg : LocallyBounded G) :
    Maximal a e G := by
  intro A hA
  obtain ⟨C,hC,h⟩ := h.eventual hA
  obtain ⟨U,hU⟩ := eventually_atTop.1 h
  let T := max 3 U
  have ht : 3 ≤ T := le_max_left ..
  obtain ⟨H,hH,hh⟩ := hg T ht
  have htl : 0 < log T := log_pos (by linarith)
  refine ⟨C+H*(log T)^A,by positivity,?_⟩
  intro X hx
  have hx1 : 1 ≤ X := by linarith
  have hp := zero_lt_one.trans_le hx1
  have hxlog : 0 < log X := log_pos (by linarith)
  rcases le_total T X with hu|hu
  · exact (hU X ((le_max_right ..).trans hu)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le) (by positivity))
  have hq := (Real.rpow_le_rpow_of_exponent_le hx1 he).trans_eq (Real.rpow_one X)
  have he' : ∀ q ∈ classes a (X^e), supError G X q ≤ H := by
    intro q hq'
    have hq0 := (EHWindow.mem_moduli.mp (classes_sub hq hq')).1
    exact supError_le (by linarith) fun y hy => hh q hq0 y ⟨hy.1,hy.2.trans hu⟩
  refine (sum_le_sum he').trans ?_
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity)]
  have hc := (class_card (a:=a) (by positivity : 0 ≤ X^e)).trans hq
  have hl := Real.rpow_le_rpow hxlog.le (log_le_log hp hu) hA.le
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc hH) hl (by positivity) (by positivity)).trans
    (le_trans (by exact le_of_eq (by ring) : X*H*(log T)^A ≤ H*(log T)^A*X)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hp.le))

theorem supError_spec (hg : LocallyBounded G) (hx : 3 ≤ X) (hq : 0 < q)
    (hy : y ∈ Set.Icc 2 X) : |G y q| ≤ supError G X q := by
  obtain ⟨H,_,h⟩ := hg X hx
  refine le_csSup ⟨H,?_⟩ ⟨y,hy,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  exact h _ hq t ht

theorem pi_bounded (a : ℤ) : LocallyBounded (piError a) := by
  intro T ht
  have ht0 : 0 ≤ T := by linarith
  refine ⟨T,ht0,?_⟩
  intro q hq y hy
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy.1
  have hc : ((primes y).card:ℝ) ≤ T := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using (Nat.floor_le hy0).trans hy.2
  have h1 : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hd := (div_le_self (Nat.cast_nonneg (primes y).card) h1).trans hc
  have ha : piAP a y q ≤ T := (Nat.cast_le.mpr (card_filter_le _ _)).trans hc
  have hb : 0 ≤ piAP a y q := Nat.cast_nonneg _
  rw [piError,abs_le]
  exact ⟨by linarith, (sub_le_self _ (by positivity)).trans ha⟩

theorem psi_bounded (a : ℤ) : LocallyBounded (error (psiAP a)) := by
  intro T ht
  have ht0 : 0 ≤ T := by linarith
  have hT := Chebyshev.psi_nonneg T
  refine ⟨T+Chebyshev.psi T,by positivity,?_⟩
  intro q hq y hy
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy.1
  have h1 : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hd := (div_le_self hy0 h1).trans hy.2
  have ha : psiAP a y q ≤ Chebyshev.psi T := by
    refine le_trans ?_ (Chebyshev.psi_mono hy.2)
    rw [psi_all]
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hb : 0 ≤ psiAP a y q := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hh : 0 ≤ y/(q.totient:ℝ) := by positivity
  rw [error,abs_le]
  constructor <;> linarith

/-- A common deduction of both bounds, with the exponent loss arbitrary. -/
theorem maximal_of_centred (ht : MainTerms) (hb : b ≤ 1) (he0 : 0 ≤ e) (he : e < b)
    (hθ : FixedEnd a b (centred (thetaAP a) unitTheta))
    (hψ : FixedEnd a b (centred (psiAP a) unitPsi)) :
    Maximal a e (piError a) ∧ Maximal a e (error (psiAP a)) := by
  have hπ := (hθ.continuous ht theta_mean hb).uniform (theta_mono a) (theta_zero a) hb he he0
  have hp := (hψ.continuous ht psi_mean hb).uniform (psi_mono a) (psi_zero a) hb he he0
  have hu := he.le.trans hb
  exact ⟨(hπ.primes ht hu).maximal hu (pi_bounded a),hp.maximal hu (psi_bounded a)⟩

end FixedPrime

end
end
end Complements
