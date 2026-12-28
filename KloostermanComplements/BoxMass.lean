module

public import KloostermanComplements.BoxLift
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean absolute values of divisor sums -/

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

def Mass (C : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ U : ℕ, (∑ i ∈ Ioc 0 U, ‖f i‖) ≤ U*C

lemma Mass.restrict (hf : Mass C f) (l U : ℕ) :
    (∑ i ∈ Ioc l U, ‖f i‖) ≤ U*C :=
  (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
    (fun _ _ _ => norm_nonneg _)).trans (hf U)

lemma Mass.mono (hf : Mass C f) (h : C ≤ B) : Mass B f :=
  fun U => (hf U).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

lemma mass_one (hf : ∀ i, ‖f i‖ ≤ 1) : Mass 1 f := by
  intro U
  refine (sum_le_sum (fun i (_ : i ∈ Ioc 0 U) => hf i)).trans_eq ?_
  simp

lemma mild_one (hf : ∀ i, ‖f i‖ ≤ 1) : Mild 0 f := by
  intro n _
  simpa only [pow_zero] using hf n

lemma harmonic_bound (hx : 1 ≤ x) (hY : (Y:ℝ) ≤ x) :
    ∑ d ∈ Icc 1 Y, (d:ℝ)⁻¹ ≤ log x + 1 := by
  have h := harmonic_floor_le_one_add_log x hx
  rw [harmonic_eq_sum_Icc] at h
  refine (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl (Nat.le_floor hY)) (fun _ _ _ => by positivity)).trans ?_
  push_cast at h
  rwa [add_comm]

lemma Mass.lifted (hf : Mass C f) (hC : 0 ≤ C) (hx : 1 ≤ x) (hY : (Y:ℝ) ≤ x)
    (hα : ∀ i, ‖α i‖ ≤ 1) : Mass (C*(log x+1)) (lift Y α f) := by
  intro U
  refine (sum_le_sum (fun n _ => lift_norm hα f Y n)).trans ?_
  rw [remap (fun _ j => ‖f j‖)]
  calc
    _ ≤ ∑ d ∈ Icc 1 Y, U * C * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d _ => ?_
      refine (hf.restrict _ _).trans ((mul_le_mul_of_nonneg_right Nat.cast_div_le hC).trans_eq ?_)
      rw [div_eq_mul_inv,mul_right_comm]
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (harmonic_bound hx hY) (by positivity)

lemma mass_from_divisors {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d)
    (hp : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ ∑ d ∈ part Y n, w d)
    (hm : ∑ d ∈ Icc 1 Y, w d / d ≤ C) : Mass C f := by
  intro U
  refine (sum_le_sum fun n hn => hp n (mem_Ioc.mp hn).1).trans ?_
  rw [remap (fun d _ => w d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg U))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [Nat.zero_div, sum_const, Nat.card_Ioc, Nat.sub_zero,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right Nat.cast_div_le (hw d)).trans_eq ?_
  ring

lemma Mild.mono {k k' : ℕ} (hf : Mild k f) (h : k ≤ k') : Mild k' f := by
  intro n hn
  have h₀ : 1 ≤ n.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  exact (hf n hn).trans (pow_le_pow_right₀ (by exact_mod_cast h₀) h)

end RoughBox

end
end
end Complements
