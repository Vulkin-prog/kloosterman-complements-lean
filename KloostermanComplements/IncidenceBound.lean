module

public import KloostermanComplements.RowPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 5.1 with the shorter interval threshold and a sharper rational approximation -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

open Filter

def ManyRational (M Z C : ℝ) (s : Finset ℤ) (f : ℤ → ℝ) (n : ℕ) :=
  ∃ t : Finset ℤ, t ⊆ s ∧ M/(10^7*C^5*Z^5) ≤ t.card ∧
    ∃ k : ℤ, 0 < k ∧ (k:ℝ) ≤ Z^37 ∧ ∀ i ∈ t, Near (k*f i) (Z^n/M^2)

def IncidenceBound (C : ℝ) (m n : ℕ) :=
  ∀ᶠ Z : ℝ in atTop, ∀ {M : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
    {s : Finset ℤ} {A : ℤ → Finset ℤ},
    Z^m ≤ M → a ∈ dyad M → s ⊆ dyad M → (∀ i ∈ s, A i ⊆ dyad M) →
    (∀ i ∈ s, Near (i*f i-b) (C*Z/M)) →
    (∀ y ∈ s, ∀ x ∈ A y, Near (cross a α x y (f y) (g x)) (C*Z/M)) →
    M^2/(C*Z) ≤ ∑ y ∈ s, ((A y).card:ℝ) → ManyRational M Z C s f n

structure Threshold (C Z : ℝ) : Prop where
  constant : 1 ≤ C
  big : 10^100 ≤ Z
  scale : C^48 ≤ Z
  den : 10^68*C^36 ≤ Z
  error : 10^73*C^46 ≤ Z

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}
variable {C : ℝ}

theorem eventual_threshold (hc : 1 ≤ C) : ∀ᶠ Z : ℝ in atTop, Threshold C Z := by
  filter_upwards [eventually_ge_atTop ((10:ℝ)^100),eventually_ge_atTop (C^48),
    eventually_ge_atTop (10^68*C^36),eventually_ge_atTop (10^73*C^46)] with Z ha hb hd he
  exact ⟨hc,ha,hb,hd,he⟩

theorem Threshold.one (h : Threshold C Z) : 1 ≤ Z := le_trans (by norm_num) h.big

theorem Threshold.geometry (h : Threshold C Z) (hm : Z^49 ≤ M) : Geometry M (C*Z) := by
  have hz := zero_lt_one.trans_le h.one
  refine ⟨h.big.trans (le_mul_of_one_le_left hz.le h.constant),?_⟩
  rw [mul_pow]
  exact ((mul_le_mul_of_nonneg_right h.scale (by positivity)).trans_eq (by ring)).trans hm

theorem Graph.strong (h : Graph M (C*Z) a α b f g s A) (hz : Threshold C Z) :
    ManyRational M Z C s f 47 := by
  obtain ⟨t,ht,hh,k,hk,hk',he⟩ := h.common
  have hp := zero_lt_one.trans_le hz.one
  rw [loss,mul_pow,← mul_assoc] at hh
  refine ⟨t,ht,hh,k,hk,hk'.trans ?_,fun i hi => (he i hi).mono ?_⟩
  · rw [mul_pow,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hz.den (by positivity)).trans_eq (by ring)
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_pow,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hz.error (by positivity)).trans_eq (by ring)

theorem lemma_5_1_stronger (hc : 1 ≤ C) : IncidenceBound C 49 47 := by
  filter_upwards [eventual_threshold hc] with Z hz M a α b f g s A hm ha hs hA hw he hd
  exact Graph.strong ⟨hz.geometry hm,ha,hs,hA,hw,he,hd⟩ hz

theorem lemma_5_1 (hc : 1 ≤ C) : IncidenceBound C 100 87 := by
  filter_upwards [lemma_5_1_stronger hc,eventually_ge_atTop (1:ℝ)]
    with Z hh hz M a α b f g s A hm ha hs hA hw he hd
  have hl := (pow_le_pow_right₀ hz (by decide : 49 ≤ 100)).trans hm
  obtain ⟨t,ht,hb,k,hk,hk',hi⟩ := hh hl ha hs hA hw he hd
  exact ⟨t,ht,hb,k,hk,hk',fun i h => (hi i h).mono (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hz (by decide)) (sq_nonneg _))⟩

end Rows

end
end
end Complements
