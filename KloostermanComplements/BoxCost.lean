module

public import KloostermanComplements.DenominatorBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total cost of the three denominator sums -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}
variable {R T : ℕ} [NeZero R] [NeZero T] {d : Den}

theorem box_card (hd : 1 ≤ D) :
    ((denBox D (D^2) (D^4)).card : ℝ) ≤ 2048^3*D^7 := by
  simp only [denBox,card_product,Nat.cast_mul]
  have hp := zero_lt_one.trans_le hd
  refine (mul_le_mul (den_card hd) (mul_le_mul (den_card (one_le_pow₀ hd))
    (den_card (one_le_pow₀ hd)) (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem one_cost (hq : q ∈ denominators D) (hc : 1 ≤ C) (hs : 1 ≤ S) :
    0 ≤ 144*q*C*S ∧ 144*q*C*S ≤ (144*2048*C*S)*D := by
  obtain ⟨hl,hu⟩ := mem_den.mp hq
  have hp := zero_lt_one.trans_le hc
  have ht := zero_lt_one.trans_le hs
  exact ⟨by positivity,le_trans (show 144*q*C*S ≤ 144*(2048*D)*C*S by gcongr)
    (le_of_eq (by ring))⟩

theorem box_cost (hh : d ∈ denBox D (D^2) (D^4)) (hc : 1 ≤ C) (hs : 1 ≤ S) :
    cost C S d.1 d.2.1 d.2.2 ≤ (144*2048*C)^3*S^3*D^7 := by
  obtain ⟨hq,hk,hl⟩ := mem_box.mp hh
  obtain ⟨a,a'⟩ := one_cost hq hc hs
  obtain ⟨b,b'⟩ := one_cost hk hc hs
  obtain ⟨c,c'⟩ := one_cost hl hc hs
  exact (mul_le_mul (mul_le_mul a' b' b (a.trans a')) c' c
    (mul_nonneg (a.trans a') (b.trans b'))).trans_eq (by ring)

def chargeCost (C : ℝ) := 216*2048^3*(144*2048*C)^3*100000

theorem chargeCost_pos (hc : 1 ≤ C) : 0 < chargeCost C := by
  have hp := zero_lt_one.trans_le hc
  unfold chargeCost
  positivity

theorem charge_total {G : Den → ℝ} {E : ℝ} (hd : 1 ≤ D) (hc : 1 ≤ C) (hs : 1 ≤ S)
    (hg : ∀ d ∈ denBox D (D^2) (D^4), G d ≤ cost C S d.1 d.2.1 d.2.2 * (100000*√E)) :
    216*∑ d ∈ denBox D (D^2) (D^4), G d ≤ chargeCost C * D^14 * S^3 * √E := by
  have hi := sum_le_card_nsmul _ _ _ (fun d h => (hg d h).trans
    (mul_le_mul_of_nonneg_right (box_cost h hc hs) (by positivity)))
  rw [nsmul_eq_mul] at hi
  have hD := zero_lt_one.trans_le hd
  have hC := zero_lt_one.trans_le hc
  have hS := zero_lt_one.trans_le hs
  have ht := hi.trans (mul_le_mul_of_nonneg_right (box_card hd) (by positivity))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 216)).trans_eq
    (by unfold chargeCost;ring)

end Spectrum

end
end
end Complements
