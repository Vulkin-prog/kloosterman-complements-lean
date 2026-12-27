module

public import KloostermanComplements.CentralReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit exponents for the improved central range -/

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
variable {t s x y z τ ρ ν : ℝ}

def base : ℝ := 1/10^17
def overhead : ℝ := base/1000
def accuracy : ℝ := overhead/2
def inputRate : ℝ := overhead/100
def skew : ℝ := 7*base
def step : ℝ := 3*base/2
def saving : ℝ := 15*base

theorem base_pos : 0 < base := by norm_num [base]
theorem overhead_pos : 0 < overhead := by norm_num [overhead,base]
theorem accuracy_pos : 0 < accuracy := by norm_num [accuracy,overhead,base]
theorem inputRate_pos : 0 < inputRate := by norm_num [inputRate,overhead,base]
theorem saving_pos : 0 < saving := by norm_num [saving,base]
theorem step_pos : 0 < step := by norm_num [step,base]

structure Cover (Y x t : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ Y^t

theorem same (h : 0 < Y) (t : ℝ) : Cover Y (Y^t) t := ⟨by positivity,le_rfl⟩

theorem Cover.weaken (h : Cover Y x t) (hy : 1 ≤ Y) (he : t ≤ s) : Cover Y x s :=
  ⟨h.nn,h.le.trans (Real.rpow_le_rpow_of_exponent_le hy he)⟩

theorem Cover.mul (h : Cover Y x t) (k : Cover Y y s) (hy : 0 < Y) :
    Cover Y (x*y) (t+s) :=
  ⟨mul_nonneg h.nn k.nn,(mul_le_mul h.le k.le k.nn (by positivity)).trans_eq
    (Real.rpow_add hy _ _).symm⟩

theorem Cover.nat (h : Cover Y x t) (m : ℕ) (hy : 0 < Y) :
    Cover Y (x^m) (t*(m:ℝ)) :=
  ⟨pow_nonneg h.nn _,(pow_le_pow_left₀ h.nn h.le m).trans_eq
    (Real.rpow_mul_natCast hy.le _ _).symm⟩

theorem Cover.real (h : Cover Y x t) (hs : 0 ≤ s) (hy : 0 < Y) :
    Cover Y (x^s) (t*s) :=
  ⟨Real.rpow_nonneg h.nn _,(Real.rpow_le_rpow h.nn h.le hs).trans_eq
    (Real.rpow_mul hy.le _ _).symm⟩

theorem Cover.div (h : Cover Y x t) (k : Y^s ≤ y) (hy : 0 < Y) :
    Cover Y (x/y) (t-s) := by
  have hp := lt_of_lt_of_le (by positivity : 0 < Y^s) k
  refine ⟨div_nonneg h.nn hp.le,?_⟩
  rw [Real.rpow_sub hy]
  exact (div_le_div_of_nonneg_right h.le hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) k)

theorem Cover.plus (h : Cover Y x t) (k : Cover Y y s) (hy : 1 ≤ Y) (he : 2 ≤ Y^overhead) :
    Cover Y (x+y) (overhead+max t s) := by
  have hp := zero_lt_one.trans_le hy
  refine ⟨add_nonneg h.nn k.nn,?_⟩
  rw [Real.rpow_add hp]
  exact (add_le_add (h.weaken hy (le_max_left t s)).le
    (k.weaken hy (le_max_right t s)).le).trans (by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity))

theorem below_power (hx : Y^s ≤ x) (ht : 0 ≤ t) (hy : 0 < Y) : Y^(s*t) ≤ x^t := by
  rw [Real.rpow_mul hy.le]
  exact Real.rpow_le_rpow (by positivity) hx ht

end Central

end
end
end Complements
