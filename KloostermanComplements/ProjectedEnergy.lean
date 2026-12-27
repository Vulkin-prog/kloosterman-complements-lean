module

public import KloostermanComplements.ProjectedModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reduced denominator pays for the square of a projected reciprocal phase -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
variable [NeZero q]

def tau (q : ℕ) := (q.divisors.card:ℝ)

theorem tau_one (q : ℕ) [NeZero q] : 1 ≤ tau q := by
  have he : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne _⟩
  unfold tau
  exact_mod_cast (show 1 ≤ q.divisors.card from card_pos.mpr ⟨_,he⟩)

theorem denominator_mem (q : ℕ) [NeZero q] (j : ℕ) : denom q j ∈ q.divisors :=
  Nat.mem_divisors.mpr ⟨den_dvd ..,NeZero.ne _⟩

theorem divisor_totient (hd : d ∈ q.divisors) : (d:ℝ) ≤ tau q * d.totient := by
  have hh := Nat.divisors_subset_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_divisors hd)
  unfold tau
  exact_mod_cast (totient_divisor_lower (Nat.pos_of_mem_divisors hd)).trans
    (Nat.mul_le_mul_right _ (card_le_card hh))

theorem denominator_level (hd : d ∈ q.divisors) (hW : 0 ≤ W) (c n : ℕ) :
    ∑ j ∈ range q with denom q j = d, (denom q j:ℝ) * ‖projected q W c n j‖^2 ≤
      tau q * W^3 := by
  have hp := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)
  have he := transfer_sq hd (pool (upto W) q) (zeta c n) fun χ hm => (mem_short χ).mp hm
  have ht := divisor_totient hd
  calc
    _ = d * ∑ j ∈ range q with denom q j = d, ‖projected q W c n j‖^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ ≤ (tau q * d.totient) * (W / d.totient * W^2) := by
      refine mul_le_mul ht (he.trans (mul_le_mul_of_nonneg_left (short_square hW c n)
        (by positivity))) (by positivity) ?_
      unfold tau
      positivity
    _ = _ := by field_simp

theorem projected_energy (q : ℕ) [NeZero q] (hW : 0 ≤ W) (c n : ℕ) :
    ∑ j ∈ range q, (denom q j:ℝ) * ‖projected q W c n j‖^2 ≤ (tau q)^2 * W^3 := by
  have hm (j : ℕ) (_ : j ∈ range q) : denom q j ∈ q.divisors := denominator_mem q j
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum fun d hd => denominator_level hd hW c n).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,tau]
  ring

theorem reciprocal_denominators (q : ℕ) [NeZero q] :
    ∑ j ∈ range q, (denom q j:ℝ)⁻¹ ≤ tau q := by
  have hm (j : ℕ) (_ : j ∈ range q) : denom q j ∈ q.divisors := denominator_mem q j
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ ∈ q.divisors, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have he := Nat.pos_of_mem_divisors hd
      trans ∑ i ∈ range q with denom q i = d, (d:ℝ)⁻¹
      · exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
      rw [slice hd,sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast unit_card d
    _ = _ := by simp [tau]

theorem projected_pair (I : Finset ℕ) (hI : I ⊆ range q) (hW : 1 ≤ W)
    (c n : ℕ) (G : ℕ → ℂ) (hK : 0 ≤ K) (hg : ∑ j ∈ I, ‖G j‖^2 / (denom q j:ℝ) ≤ K^2) :
    ‖∑ j ∈ I, G j * projected q W c n j‖ ≤ K * tau q * W^2 := by
  have ht := tau_one q
  have he := (sum_le_sum_of_subset_of_nonneg hI
    (f := fun j => (denom q j:ℝ) * ‖projected q W c n j‖^2) (fun _ _ _ => by positivity)).trans
      (projected_energy q (zero_le_one.trans hW) c n)
  refine (norm_sum_le _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  have hs : (∑ j ∈ I, ‖G j * projected q W c n j‖)^2 ≤
      (∑ j ∈ I, ‖G j‖^2 / (denom q j:ℝ)) *
        ∑ j ∈ I, (denom q j:ℝ)*‖projected q W c n j‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) fun j _ => ?_
    have := den_pos (NeZero.pos q) j
    rw [norm_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact hs.trans ((mul_le_mul hg he (by positivity) (sq_nonneg _)).trans (by
    rw [mul_pow,mul_pow,← pow_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hW (by decide : 3 ≤ 2*2)) (sq_nonneg _)) (sq_nonneg _)))

theorem projected_l1 (q : ℕ) [NeZero q] (hW : 1 ≤ W) (c n : ℕ) (G : ℕ → ℂ)
    (hL : 0 ≤ L) (hg : ∀ j ∈ range q, ‖G j‖ ≤ L) :
    ‖∑ j ∈ range q, G j * projected q W c n j‖ ≤ L * (tau q)^2 * W^2 := by
  have ht := tau_one q
  rw [sq,← mul_assoc L]
  refine projected_pair _ (Subset.refl _) hW c n G (by positivity) ?_
  calc
    _ ≤ L^2 * ∑ j ∈ range q, (denom q j:ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg j hj) 2)
          (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((reciprocal_denominators q).trans
        (le_self_pow₀ ht (by decide))) (sq_nonneg _)

end Central

end
end
end Complements
