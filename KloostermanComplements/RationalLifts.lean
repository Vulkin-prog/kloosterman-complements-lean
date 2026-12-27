module

public import KloostermanComplements.ProjectedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The centered difference of the two rational frequencies -/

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

def diff (q d : ℕ) (h : ℤ) (j : ℕ) : ℝ := (h:ℝ)/d-(j:ℝ)/q

def lifted (q d : ℕ) (h : ℤ) (j : ℕ) : ℤ := j+q*round (diff q d h j)

def gap (q d : ℕ) (h : ℤ) (j : ℕ) : ℤ := d*lifted q d h j - h*q

def active (q d : ℕ) (h : ℤ) := (range q).filter fun j => gap q d h j ≠ 0

theorem lifted_cast (q d : ℕ) (h : ℤ) (j : ℕ) : (lifted q d h j:ZMod q) = j := by
  simp [lifted]

theorem gap_injective (hd : 0 < d) (q : ℕ) (h : ℤ) : Set.InjOn (gap q d h) (range q) := by
  intro i hi j hj he
  have he' : lifted q d h i = lifted q d h j := by
    exact mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) (sub_left_inj.mp he)
  have hc := congrArg (fun z : ℤ => (z:ZMod q)) he'
  rw [lifted_cast,lifted_cast] at hc
  simpa only [ZMod.val_cast_of_lt (mem_range.mp hi),ZMod.val_cast_of_lt (mem_range.mp hj)]
    using congrArg ZMod.val hc

theorem gap_distance (hq : 0 < q) (hd : 0 < d) (h : ℤ) (j : ℕ) :
    |(gap q d h j:ℝ)| = (d:ℝ)*q * FreeNumerator.circ (diff q d h j) := by
  rw [FreeNumerator.circ,← abs_of_pos (by positivity : 0 < (d:ℝ)*q),← abs_mul]
  apply abs_eq_abs.mpr
  right
  unfold gap lifted diff
  push_cast
  field_simp
  ring

theorem gap_bound (hq : 0 < q) (hd : 0 < d) (h : ℤ) (j : ℕ) :
    |(gap q d h j:ℝ)| ≤ (d:ℝ)*q/2 := by
  rw [gap_distance hq hd]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) (by positivity)).trans_eq (by ring)

theorem gap_zero (hq : 0 < q) (hd : 0 < d) (hz : gap q d h j = 0) :
    denom q j ≤ d := by
  have he : q ∣ d*j := by
    rw [← ZMod.natCast_eq_zero_iff]
    have ht := congrArg (fun x : ℤ => (x:ZMod q)) hz
    simpa only [gap,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero,
      lifted_cast,ZMod.natCast_self,mul_zero,sub_zero,Nat.cast_mul] using ht
  apply Nat.le_of_dvd hd
  rw [denom,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left q j) (Nat.gcd_pos_of_pos_left j hq),
    mul_comm,← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_left ..) he

theorem gap_dvd (q d : ℕ) (h : ℤ) (j : ℕ) : (q.gcd j:ℤ) ∣ gap q d h j := by
  have hq : (q.gcd j:ℤ) ∣ q := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q j)
  have hj : (q.gcd j:ℤ) ∣ j := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q j)
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_add hj (dvd_mul_of_dvd_left hq _)) _)
    (dvd_mul_of_dvd_right hq _)

theorem gap_price (h : ℤ) (hj : j ∈ active q d h) :
    (q:ℝ) ≤ |(gap q d h j:ℝ)| * denom q j := by
  have he := Int.le_of_dvd (abs_pos.mpr (mem_filter.mp hj).2)
    (by
      rcases le_total 0 (gap q d h j) with hx|hx
      · rw [abs_of_nonneg hx]; exact gap_dvd q d h j
      rw [abs_of_nonpos hx]
      exact dvd_neg.mpr (gap_dvd q d h j) : (q.gcd j:ℤ) ∣ |gap q d h j|)
  have hl : (q.gcd j:ℝ) ≤ |(gap q d h j:ℝ)| := by exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
  unfold denom
  exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left q j)).symm.le

end Central

end
end
end Complements
