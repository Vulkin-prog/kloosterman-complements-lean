module

public import KloostermanComplements.Preimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing a common factor by Cauchy and splitting the ordered pairs -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {ι κ : Type*}

theorem square_mean_le (s : Finset ι) (G : ι → ℂ) (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ x ∈ s, u x * G x‖^2 ≤ s.card * ∑ x ∈ s, ‖G x‖^2 := by
  have he : ‖∑ x ∈ s, u x * G x‖ ≤ ∑ x ∈ s, ‖G x‖ :=
    norm_sum_le_of_le _ fun x _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu _)
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => 1) (fun x => ‖G x‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by simpa using hc)

theorem re_square (z : ℂ) : ‖z‖^2 = (z * star z).re := by
  change _ = (z * starRingEnd ℂ z).re
  rw [Complex.mul_conj,Complex.sq_norm,Complex.ofReal_re]

def cross (s : Finset ι) (G : κ → ι → ℂ) (B C : κ) :=
  ∑ x ∈ s, G B x * star (G C x)

theorem cross_sum (s : Finset ι) (t : Finset κ) (G : κ → ι → ℂ) :
    ∑ x ∈ s, ‖∑ B ∈ t, G B x‖^2 =
      ∑ B ∈ t, ∑ C ∈ t, (cross s G B C).re := by
  simp only [re_square,star_sum,sum_mul,mul_sum,Complex.re_sum,cross]
  rw [sum_comm, sum_comm (s := t) (t := t)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem row_cross (s : Finset ι) (t : Finset κ) (G : κ → ι → ℂ)
    (B : κ) (P : κ → Prop) [DecidablePred P] {M N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hp : ((t.filter P).card:ℝ) ≤ M)
    (ha : ∀ C ∈ t, ‖cross s G B C‖ ≤ K)
    (hb : ∀ C ∈ t, ¬ P C → ‖cross s G B C‖ ≤ N) :
    ∑ C ∈ t, (cross s G B C).re ≤ M*K + t.card*N := by
  rw [← sum_filter_add_sum_filter_not t P]
  apply add_le_add
  · have he := sum_le_sum (s := t.filter P) (fun C h =>
      (Complex.re_le_norm _).trans (ha C (mem_filter.mp h).1))
    rw [sum_const,nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right hp hK)
  · have he := sum_le_sum (s := t.filter (fun C => ¬ P C)) (fun C h =>
      (Complex.re_le_norm _).trans (hb C (mem_filter.mp h).1 (mem_filter.mp h).2))
    rw [sum_const,nsmul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hN)

theorem summed_cross (s : Finset ι) (t : Finset κ) (G : κ → ι → ℂ)
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (P : κ → κ → Prop) [∀ j, DecidablePred (P j)]
    {M N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hp : ∀ B ∈ t, ((t.filter (P B)).card:ℝ) ≤ M)
    (ha : ∀ B ∈ t, ∀ C ∈ t, ‖cross s G B C‖ ≤ K)
    (hb : ∀ B ∈ t, ∀ C ∈ t, ¬ P B C → ‖cross s G B C‖ ≤ N) :
    ‖∑ x ∈ s, u x * ∑ B ∈ t, G B x‖^2 ≤ s.card * (t.card * (M*K + t.card*N)) := by
  refine (square_mean_le s _ u hu).trans ?_
  rw [cross_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum fun B h => row_cross s t G B (P B) hN hK
    (hp B h) (ha B h) (hb B h)).trans_eq (by rw [sum_const,nsmul_eq_mul])

end Plane

end
end
end Complements
