module

public import KloostermanComplements.BoxWeights
public import KloostermanComplements.PrimeUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A power saving after six short divisor sums -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace RoughBox
open Filter
open scoped BigOperators

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

lemma scale_cost (hx : 2 ≤ x) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ 17*x)
    (hy : (Y:ℝ) ≤ x^(1/2000:ℝ)) :
    x^(501/1000:ℝ) * ((Y:ℝ)^6 * (C * (N:ℝ)^(493/1000:ℝ))) ≤
      (C*17)*x^(997/1000:ℝ) := by
  have hp : 0 < x := by linarith
  have h₀ : (N:ℝ)^(493/1000:ℝ) ≤ 17*x^(493/1000:ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hN (by norm_num : (0:ℝ) ≤ 493/1000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 17)
      (by norm_num : (493:ℝ)/1000 ≤ 1)).trans_eq (Real.rpow_one 17)) (by positivity)
  have hy' := pow_le_pow_left₀ (Nat.cast_nonneg _) hy 6
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hy' (mul_le_mul_of_nonneg_left h₀ hC)
    (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp.le,
    show (997:ℝ)/1000 = 501/1000 + (1/2000*(6:ℕ) + 493/1000) by norm_num,
    Real.rpow_add hp, Real.rpow_add hp]
  ring

lemma Comparison.model_cost (hc : Comparison C) (hC : 0 ≤ C) (hx : 2 ≤ x)
    (hq : S ⊆ FixedPrime.classes a (x^(501/1000:ℝ)))
    (hp : ((U*V*W:ℕ):ℝ) ≤ 16*x) (l r s : ℕ)
    (hy : (Y:ℝ) ≤ x^(1/2000:ℝ)) (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    total a S (Ioc l U) (Ioc r V) (Ioc s W) (model Y α β) (model Y α β) (model Y α β) ≤
      (C*17)*x^(997/1000:ℝ) := by
  let N := ⌈16*x⌉₊
  have hx1 : 1 ≤ x := by linarith
  have hxN : 16*x ≤ (N:ℝ) := Nat.le_ceil _
  have hn : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N by linarith)
  have hN : (N:ℝ) ≤ 17*x := by
    have hu : (N:ℝ) < 16*x+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hprod := Nat.cast_le.mp (hp.trans hxN)
  have hs : (S.card:ℝ) ≤ x^(501/1000:ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card (hq.trans (filter_subset _ _)))).trans ?_
    simp only [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  let T := (Y:ℝ)^6 * (C * (N:ℝ)^(493/1000:ℝ))
  have ht : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ ∑ _ ∈ S, T := by
      refine sum_le_sum fun q h => ?_
      obtain ⟨hq',ha⟩ := mem_filter.mp (hq h)
      obtain ⟨hpos,hb⟩ := mem_Icc.mp hq'
      have hQ : (q:ℝ) ≤ (N:ℝ)^(101/200:ℝ) :=
        (Nat.le_floor_iff (by positivity : 0 ≤ x^(501/1000:ℝ))).mp hb |>.trans
          ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (501:ℝ)/1000 ≤ 101/200)).trans
            (Real.rpow_le_rpow (by linarith) (by linarith only [hx,hxN]) (by norm_num)))
      exact (hc.six hC hn hpos ha hQ hα hβ Y).volume hprod l r s
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hs ht).trans (scale_cost hx hC hN hy)

theorem Comparison.model_log (hc : Comparison C) (hC : 0 ≤ C) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ {a : ℤ} {S : Finset ℕ} {Y l U r V s W : ℕ}
      {α β : ℕ → ℂ}, S ⊆ FixedPrime.classes a (x^(501/1000:ℝ)) →
      ((U*V*W:ℕ):ℝ) ≤ 16*x → (Y:ℝ) ≤ x^(1/2000:ℝ) →
      (∀ i, ‖α i‖ ≤ 1) → (∀ i, ‖β i‖ ≤ 1) →
      total a S (Ioc l U) (Ioc r V) (Ioc s W) (model Y α β) (model Y α β) (model Y α β) ≤
        (C*17)*x/(log x)^A := by
  filter_upwards [eventually_ge_atTop (2:ℝ),FixedPrime.log_cost A (by norm_num : (0:ℝ) < 3/1000)]
    with x hx h a S Y l U r V s W α β hq hp hy hα hβ
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := Real.log_pos (by linarith)
  refine (hc.model_cost hC hx hq hp l r s hy hα hβ).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_) (by positivity)
  rw [← Real.rpow_add hx0]
  norm_num

end RoughBox

end
end
end Complements
