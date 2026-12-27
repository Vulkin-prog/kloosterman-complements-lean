module

public import KloostermanComplements.RationalKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact cancellation of the zero mode before estimating the projected terms -/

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
variable [NeZero q]

theorem twist_formula (hc : c.Coprime q) (W : ℝ) (J : Finset ℕ) (n : ℕ) (F : ℕ → ℂ) :
    ∑ m ∈ J, F m * chiDelta W q c (m*n) =
      ∑ j ∈ range q, ((∑ m ∈ J, F m * conj (ray q j m))/(q:ℂ)) * stripped q W c n j := by
  have he (m : ℕ) : chiDelta W q c (m*n) =
      (∑ j ∈ range q, conj (ray q j m)*stripped q W c n j)/(q:ℂ) := by
    rw [stripped_formula hc]
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    field_simp
  simp only [he,sum_div,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def major (q d : ℕ) (h : ℤ) (J : Finset ℕ) (c n : ℕ) :=
  ∑ j ∈ active q d h, coefficient q d h J j * mainTerm q c n j

theorem twist_major (hc : c.Coprime q) (hx : Logs X Z) (hd : 0 < d)
    (hu : (d:ℝ)*q/2 ≤ X) (hw : (d:ℝ) ≤ W) (h : ℤ) (hJ : Segment M J) (n : ℕ) :
    ‖(∑ m ∈ J, modulation d h m * chiDelta W q c (m*n)) - major q d h J c n‖ ≤
      ((d:ℝ)*Z/√q) * tau q * W^2 := by
  have hW := (show (1:ℝ) ≤ d by exact_mod_cast hd).trans hw
  rw [twist_formula hc,remove_zero hc hd hw h,major]
  simp_rw [← coefficient_eq,stripped,mul_sub,sum_sub_distrib,sub_right_comm,
    sub_self,zero_sub,norm_neg]
  exact projected_bound hx hd hu hW h hJ c n

def inner (W : ℝ) (q c m n : ℕ) :=
  (q.totient:ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor:ℝ) ≤ W, zeta c (m*n) χ

theorem inner_formula (W : ℝ) (J : Finset ℕ) (c n : ℕ) (F : ℕ → ℂ) :
    ∑ m ∈ J, F m * inner W q c m n =
      ∑ j ∈ range q, ((∑ m ∈ J, F m * conj (ray q j m))/(q:ℂ)) * projected q W c n j := by
  have he (m : ℕ) : inner W q c m n =
      (∑ j ∈ range q, conj (ray q j m)*projected q W c n j)/(q:ℂ) := by
    rw [projected_formula,inner]
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    field_simp
  simp only [he,sum_div,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem inner_bound (hw : 1 ≤ W) (c n : ℕ) (hL : 0 ≤ L)
    (hF : ∀ ξ : ℝ, ‖∑ m ∈ J, F m * phase (-ξ*m)‖ ≤ L) :
    ‖∑ m ∈ J, F m * inner W q c m n‖ ≤ (L/q) * (tau q)^2 * W^2 := by
  rw [inner_formula]
  refine projected_l1 q hw c n _ (by positivity) fun j _ => ?_
  rw [norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (hF (j/q))) (by positivity)
  refine congrArg norm (sum_congr rfl fun m _ => ?_)
  rw [ray,← FreeNumerator.phase_neg,neg_mul,mul_comm (j/(q:ℝ))]

end Central

end
end
end Complements
