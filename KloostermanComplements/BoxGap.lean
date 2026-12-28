module

public import KloostermanComplements.BoxEstimate
public import KloostermanComplements.BoxMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error between two levels of sifting -/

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

structure Controlled (x : ℝ) (f : ℕ → ℂ) : Prop where
  size : Mild 2 f
  mass : Mass ((log x+1)^2) f

def Gap (x E : ℝ) (f : ℕ → ℂ) : Prop :=
  (∀ i : ℕ, 1 ≤ i → ‖f i‖ ≤ 2*(i.divisors.card:ℝ)^2) ∧
  Mass (1/(log x+1)^(E+4)) f

theorem control_one (h : ∀ i, ‖f i‖ ≤ 1) (hx : 1 ≤ x) :
    Controlled x f := by
  have hh : 1 ≤ log x + 1 := by linarith [log_nonneg hx]
  exact ⟨(mild_one h).mono (by decide), (mass_one h).mono (one_le_pow₀ hh)⟩

theorem control_lift (h : ∀ i, ‖f i‖ ≤ 1) (hα : ∀ i, ‖α i‖ ≤ 1)
    (hx : 1 ≤ x) (hY : (Y:ℝ) ≤ x) :
    Controlled x (lift Y α f) := by
  have hh : 1 ≤ log x + 1 := by linarith [log_nonneg hx]
  refine ⟨((mild_one h).lifted hα Y).mono (by decide),?_⟩
  apply ((mass_one h).lifted zero_le_one hx hY hα).mono
  rw [one_mul,sq]
  exact le_mul_of_one_le_left (by linarith) hh

theorem control_model (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (hx : 1 ≤ x) (hY : (Y:ℝ) ≤ x) :
    Controlled x (model Y α β) := by
  have h : ∀ i : ℕ, ‖(1 : ℕ → ℂ) i‖ ≤ 1 := by simp
  have hh : 1 ≤ log x + 1 := by linarith [log_nonneg hx]
  refine ⟨((mild_one h).lifted hβ Y).lifted hα Y,?_⟩
  apply (((mass_one h).lifted zero_le_one hx hY hβ).lifted (by positivity) hx hY hα).mono
  rw [one_mul,sq]

lemma gap_lift {E : ℝ} (h : ∀ i, ‖f i‖ ≤ 1) (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (hx : 1 ≤ x) (hY : (Y:ℝ) ≤ x)
    (hgap : Mass (1/(log x+1)^(E+5)) (lift Y β 1 - f)) :
    Gap x E (model Y α β - lift Y α f) := by
  have hh : 1 ≤ log x + 1 := by linarith [log_nonneg hx]
  have hp : 0 < log x + 1 := by linarith
  constructor
  · intro i hi
    rw [Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((control_model hα hβ hx hY).size i hi) ((control_lift h hα hx hY).size i hi))
  · rw [model,← lift_sub]
    apply (hgap.lifted (by positivity) hx hY hα).mono
    rw [show E+5 = E+4+1 by ring,Real.rpow_add_one hp.ne']
    apply le_of_eq
    field_simp

lemma gap_volume {E : ℝ} (hx : 1 ≤ x) (hf : Gap x E f) (hg : Controlled x g)
    (hh : Controlled x h) (hprod : ((U*V*W:ℕ):ℝ) ≤ 16*x) (l r s : ℕ) :
    (∑ i ∈ Ioc l U, ‖f i‖) * (∑ j ∈ Ioc r V, ‖g j‖) * (∑ k ∈ Ioc s W, ‖h k‖) ≤
      16*x/(log x+1)^E := by
  have hp : 0 < log x+1 := by linarith [log_nonneg hx]
  refine (mul_le_mul (mul_le_mul (hf.2.restrict l U) (hg.mass.restrict r V)
    (by positivity) (by positivity)) (hh.mass.restrict s W) (by positivity) (by positivity)).trans ?_
  refine le_trans (b := ((U*V*W:ℕ):ℝ)/(log x+1)^E) (le_of_eq ?_)
    (div_le_div_of_nonneg_right hprod (by positivity))
  rw [Real.rpow_add hp]
  norm_num
  field_simp

lemma log_gap {E : ℝ} (hE : 0 ≤ E) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2*C*(log x)^(-log (log x)) ≤ 1/(log x+1)^(E+5) := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*C)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1+2*(E+5)))]
    with x h₂ hc hL
  change 1 + 2*(E+5) ≤ log (log x) at hL
  have hp : 0 < log x := by linarith
  have h1 : 1 ≤ log x := by linarith
  have hu : log x+1 ≤ (log x)^2 := by nlinarith
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul hc (Real.rpow_le_rpow (by positivity) hu (by positivity : 0 ≤ E+5))
    (by positivity) hp.le).trans ?_
  rw [← Real.rpow_natCast_mul hp.le]
  calc
    _ = (log x) ^ (1+2*(E+5)) := by
      rw [Real.rpow_add hp, Real.rpow_one]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 hL

end RoughBox

end
end
end Complements
