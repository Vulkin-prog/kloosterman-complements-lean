module

public import KloostermanComplements.LowMellin
public import BilinearSampling.Overhead
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformity in the modulus, conductor and Mellin cutoffs -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

open Filter

variable {X S ε θ : ℝ}

structure Range (X : ℝ) (p R : ℕ) (A K Q T : ℝ) : Prop where
  lower : X ≤ p
  upper : (p:ℝ) ≤ X^4
  length : 1 ≤ R
  conductors : (R:ℝ) ≤ X^(1/100:ℝ)
  positive : 1 ≤ T
  frequencies : T ≤ X^(1/100:ℝ)
  scale : 1 ≤ A
  variation : 0 ≤ K
  start : A ≤ Q
  weight : K ≤ Q

omit [NeZero p] in
theorem powers_room (hs : 20 ≤ S) (hx : S^100 ≤ p) (hr : (R:ℝ) ≤ S)
    (ht : 1 ≤ T) (hT : T ≤ S) (ha : 1 ≤ A) (hA : A ≤ S) (hQ : Q ≤ S)
    (hq : 1 ≤ Q) :
    8*R ≤ p ∧ 2*(R:ℝ)^2*T^2 ≤ p ∧ 8*(R:ℝ)*T*A^3 < (p:ℝ) ∧
    R^2 ≤ p ∧ (18*T*Q)*(R:ℝ)^12 ≤ p := by
  have hs' : 1 ≤ S := by linarith
  have h₁ := zero_lt_one.trans_le hs'
  have h₂ := zero_lt_one.trans_le ht
  have h₃ := zero_lt_one.trans_le ha
  have h₄ := zero_lt_one.trans_le hq
  have he : S^2 ≤ p := (pow_le_pow_right₀ hs' (by decide : (2:ℕ) ≤ 100)).trans hx
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hb : (8:ℝ)*R ≤ p := le_trans
      (mul_le_mul (by linarith : 8 ≤ S) hr (Nat.cast_nonneg _) h₁.le)
      (by rw [← sq];exact he)
    exact_mod_cast hb
  · calc
      _ ≤ S*S^2*S^2 := by gcongr;linarith
      _ = S^5 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hs' (by decide : (5:ℕ) ≤ 100)).trans hx
  · calc
      _ ≤ 8*S*S*S^3 := by gcongr
      _ < S*S*S*S^3 := by gcongr;linarith
      _ = S^6 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hs' (by decide : (6:ℕ) ≤ 100)).trans hx
  · exact_mod_cast ((pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2).trans he)
  calc
    _ ≤ S*S*S*S^12 := by gcongr;linarith
    _ = S^15 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hs' (by decide : (15:ℕ) ≤ 100)).trans hx

omit [NeZero p] in
theorem overhead_log (hu : (p:ℝ) ≤ X^4) (hp : 0 < p) :
    1+log p ≤ Sampling.overhead X := by
  have he := Real.log_le_log (Nat.cast_pos.mpr hp) (hu.trans (le_max_right 1 _))
  have hl := Real.log_nonneg (le_max_left 1 (X^4))
  unfold Sampling.overhead
  exact le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)

theorem eventual_budget (hθ : 0 < θ) (hθ' : θ ≤ 1/100) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {R : ℕ} {A K T : ℝ},
      Range X p R A K (X^θ) T →
      Budget p R A K (X^θ) T ∧ R^2 ≤ p ∧ (18*T*X^θ)*(R:ℝ)^12 ≤ p := by
  filter_upwards [eventually_ge_atTop (1:ℝ), Sampling.overhead_small hθ,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).eventually (eventually_ge_atTop 20)]
    with X hx ho hs p _ R A K T h
  have hq := Real.one_le_rpow hx hθ.le
  have hu := Real.rpow_le_rpow_of_exponent_le hx hθ'
  have he : (X^(1/100:ℝ))^100 ≤ p := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hx),
      show (1/100:ℝ)*↑(100:ℕ) = 1 by norm_num,Real.rpow_one]
    exact h.lower
  obtain ⟨hc,hm,ht,hr,hf⟩ := powers_room hs he h.conductors h.positive h.frequencies
    h.scale (h.start.trans hu) hu hq
  refine ⟨⟨h.length,h.scale,h.variation,h.positive,hc,hm,ht,hq,h.start,h.weight,
    (overhead_log h.upper (NeZero.pos _)).trans ho,?_⟩,hr,hf⟩
  exact fun i hi => (Sampling.tau_le ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans h.upper)).trans ho

end Mellin

end
end
end Complements
