module

public import KloostermanComplements.LocalBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisor majorants and complete twists of the actual product -/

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
open FreeNumerator (Segment Logs phase)

open FreeNumerator.Conduct (twistI chare chare_nn fixed_band in_window)
open DirichletCharacter
variable {s : Finset ℕ} {χ : DC q} {ψ : DC d}
    {E L₀ D₁ R₁ x y t : ℝ} {K₀ B₀ A₀ v₀ j₀ : ℕ}

theorem twist_product (hu : 0 < U) (hv : 0 < V) (huv : U*V = M)
    (u v : ℕ → ℂ) (χ : DC q) :
    twistI (productSeq U V u v) (sourceBand M) χ =
      twistI u (box U) χ * twistI v (box V) χ := by
  subst M
  rw [twistI,product_apply hu hv u v (fun m => χ m),twistI,twistI]
  rw [sum_mul]
  simp only [mul_sum,Nat.cast_mul,map_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def factorizations (U V : ℝ) (m : ℕ) :=
  ((box U) ×ˢ (box V)).filter fun z => z.1*z.2 = m

theorem pair_count (hm : 0 < m) (U V : ℝ) :
    ((factorizations U V m).card:ℝ) ≤ tau m := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨⟨z.2,(mem_filter.mp hz).2.symm⟩,hm.ne'⟩
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' (hi : i = i')
    subst i'
    have h₀ : i*j = m := (mem_filter.mp hij).2
    have h₁ : i*j' = m := (mem_filter.mp hij').2
    have he : i ≠ 0 := by intro h;rw [h,zero_mul] at h₀;omega
    exact Prod.ext rfl (mul_left_cancel₀ he (h₀.trans h₁.symm))

theorem tau_dvd (hm : 0 < m) (hi : i ∣ m) : tau i ≤ tau m :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hm.ne' hi))

theorem product_mild (hu : Mild C k U u) (hv : Mild C k V v) (hC : 1 ≤ C) (hm : 0 < m) :
    ‖productSeq U V u v m‖ ≤ C^2*tau m^(2*k+1) := by
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  have hc := zero_lt_one.trans_le hC
  have he : productSeq U V u v m = ∑ z ∈ factorizations U V m, u z.1 * v z.2 := by
    rw [factorizations,sum_filter,sum_product]
    rfl
  rw [he]
  refine (norm_sum_le_of_le _ (fun z hz => show ‖u z.1*v z.2‖ ≤
    C*tau m^k * (C*tau m^k) from ?_)).trans ?_
  · obtain ⟨hz,h⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    have hd := tau_dvd hm (show z.1 ∣ m from ⟨z.2,h.symm⟩)
    have hd' := tau_dvd hm (show z.2 ∣ m from ⟨z.1,(mul_comm ..).trans h |>.symm⟩)
    rw [norm_mul]
    exact mul_le_mul ((hu _ hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hd k) hc.le))
      ((hv _ hj).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' k) hc.le)) (norm_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (pair_count hm U V) (by positivity)).trans_eq ?_
    rw [pow_succ,two_mul,pow_add]
    ring

end Central

end
end
end Complements
