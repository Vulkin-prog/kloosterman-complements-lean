module

public import KloostermanComplements.GapWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interval coefficient and the projected part away from the zero mode -/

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

def modulation (d : ℕ) (h : ℤ) (m : ℕ) := phase (m*((h:ℝ)/d))

def coefficient (q d : ℕ) (h : ℤ) (J : Finset ℕ) (j : ℕ) :=
  (∑ m ∈ J, phase (m * diff q d h j))/(q:ℂ)

theorem coefficient_eq (q d : ℕ) (h : ℤ) (J : Finset ℕ) (j : ℕ) :
    coefficient q d h J j =
      (∑ m ∈ J, modulation d h m * conj (ray q j m))/(q:ℂ) := by
  simp only [coefficient,modulation,diff,ray,mul_sub,FreeNumerator.phase_sub]

theorem coefficient_bound (hq : 0 < q) (hd : 0 < d) (hj : j ∈ active q d h)
    (hJ : Segment M J) : ‖coefficient q d h J j‖ ≤ d*|(gap q d h j:ℝ)|⁻¹ := by
  have ht : 0 < |(gap q d h j:ℝ)| := abs_pos.mpr (by exact_mod_cast (mem_filter.mp hj).2)
  have he := FreeNumerator.geometric hJ (diff q d h j)
  have hc : 0 ≤ FreeNumerator.circ (diff q d h j) := abs_nonneg _
  rw [coefficient,norm_div,Complex.norm_natCast,← div_eq_mul_inv,div_le_div_iff₀
    (by positivity) ht,gap_distance hq hd]
  rw [mul_left_comm]
  have hh := norm_nonneg (∑ m ∈ J, phase (m * diff q d h j))
  exact mul_le_of_le_one_right (by positivity) (by nlinarith)

theorem coefficient_square (hq : 0 < q) (hd : 0 < d) (hj : j ∈ active q d h)
    (hJ : Segment M J) :
    ‖coefficient q d h J j‖^2 / (denom q j:ℝ) ≤
      (d:ℝ)^2/q * |(gap q d h j:ℝ)|⁻¹ := by
  have ht : 0 < |(gap q d h j:ℝ)| := abs_pos.mpr (by exact_mod_cast (mem_filter.mp hj).2)
  have hr := den_pos hq j
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (coefficient_bound hq hd hj hJ) 2) (by positivity)).trans ?_
  have hq' := gap_price h hj
  field_simp
  exact hq'

theorem square_sum (hx : Logs X Z) (hq : 0 < q) (hd : 0 < d)
    (hu : (d:ℝ)*q/2 ≤ X) (h : ℤ) (hJ : Segment M J) :
    ∑ j ∈ active q d h, ‖coefficient q d h J j‖^2 / (denom q j:ℝ) ≤
      (d:ℝ)^2/q * (2*Z) := by
  refine (sum_le_sum fun _ hj => coefficient_square hq hd hj hJ).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (gap_sum hx hq hd hu h) (by positivity)

theorem projected_bound [NeZero q] (hx : Logs X Z) (hd : 0 < d)
    (hu : (d:ℝ)*q/2 ≤ X) (hW : 1 ≤ W) (h : ℤ) (hJ : Segment M J) (c n : ℕ) :
    ‖∑ j ∈ active q d h, coefficient q d h J j * projected q W c n j‖ ≤
      ((d:ℝ)*Z/√q) * tau q * W^2 := by
  have hz := hx.big
  have hq := NeZero.pos q
  refine projected_pair _ (filter_subset ..) hW c n _ (by positivity) ?_
  refine (square_sum hx hq hd hu h hJ).trans ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
    (by positivity)

end Central

end
end
end Complements
