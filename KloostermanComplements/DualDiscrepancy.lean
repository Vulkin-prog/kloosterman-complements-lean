module

public import KloostermanComplements.OutputVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single dual sequence tests arbitrary sums over the moduli -/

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

def action (a : ℤ) (W Q : ℝ) (I : Finset ℕ) (u G : ℕ → ℂ) (m : ℕ) :=
  ∑ q ∈ moduli a Q, u q * ∑ n ∈ I, G n * chiDelta W q (target a q) (m*n)

theorem action_sum (a : ℤ) (W Q : ℝ) (I J : Finset ℕ) (F G u : ℕ → ℂ) :
    ∑ m ∈ J, F m * action a W Q I u G m =
      ∑ q ∈ moduli a Q, u q * entry a W I J F G q := by
  simp only [action,entry,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem action_bound (hu : ∀ q, ‖u q‖ ≤ 1) (a : ℤ) (W Q : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ) :
    ‖∑ m ∈ J, F m * action a W Q I u G m‖ ≤ discrepancy a W Q I J F G := by
  rw [action_sum]
  refine norm_sum_le_of_le _ fun q _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu q)

theorem action_dual (a : ℤ) (W Q : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ) :
    ∃ V : ℕ → ℂ, discrepancy a W Q I J F G = ‖∑ m ∈ J, F m * V m‖ ∧
      ∀ (s : Finset ℕ) (f : ℕ → ℂ), ‖∑ m ∈ s, f m * V m‖ ≤ discrepancy a W Q I s f G := by
  let u q := polar (entry a W I J F G q)
  refine ⟨action a W Q I u G,?_,fun s f => action_bound (fun _ => polar_norm _) ..⟩
  have hn : 0 ≤ discrepancy a W Q I J F G := by
    unfold discrepancy total
    exact sum_nonneg fun _ _ => norm_nonneg _
  rw [action_sum]
  simp only [u,polar_apply,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg hn).symm

theorem discrepancy_add {F₁ F₂ : ℕ → ℂ} (he : ∀ m ∈ J, F m = F₁ m + F₂ m) :
    discrepancy a W Q I J F G ≤ discrepancy a W Q I J F₁ G + discrepancy a W Q I J F₂ G := by
  obtain ⟨V,h,hV⟩ := action_dual a W Q I J F G
  have he' : (∑ m ∈ J, F m * V m) =
      (∑ m ∈ J, F₁ m * V m) + ∑ m ∈ J, F₂ m * V m := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun m hm => by rw [he m hm,add_mul]
  rw [h,he']
  exact (norm_add_le ..).trans (add_le_add (hV ..) (hV ..))

end Central

end
end
end Complements
