module

public import KloostermanComplements.FourOnColumn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direct lifts with both original moduli retained -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {a q Q p p' l r r' n n' m m' t t' b b' k k' D : ℤ}

theorem coprime_on_support (h : IsCoprime q a) (he : q ∣ m*n-a) :
    IsCoprime q m ∧ IsCoprime q n := by
  obtain ⟨z,hz⟩ := he
  have H := h.add_mul_right_right z
  rw [mul_comm z,← hz,add_sub_cancel] at H
  exact IsCoprime.mul_right_iff.mp H

/-- The extra factor r in the definition of k clears the common part
of the two moduli. Neither modulus has to be divided by their gcd. -/
def second (a q p r n m : ℤ) := p*m - r*((m*n-a)/q)

def slope (Q p r b t : ℤ) := r*(p*t-b)/Q

theorem second_eq (he : r*n = q*p - Q*l) (hm : q ∣ m*n-a) :
    q * second a q p r n m = Q*l*m + a*r := by
  have ht := Int.mul_ediv_cancel' hm
  unfold second
  linear_combination -r * ht - m * he

theorem quotient_eq (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r) :
    r*(m*n-a) = q*(p*m-b) := by
  linear_combination m * he + hb

theorem cleared (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r)
    (ht : Q ∣ t*n-a) (hQ : IsCoprime Q a) : Q ∣ r*(p*t-b) := by
  have hn := (coprime_on_support hQ ht).2
  obtain ⟨u,hu⟩ := ht
  have hd : q*(p*t-b) = Q*(r*u + l*(t-m)) := by linear_combination r*hu - t*he - hb
  apply hn.dvd_of_dvd_mul_left
  exact ⟨p*(r*u + l*(t-m)) - l*(p*t-b),by linear_combination (p*t-b)*he + p*hd⟩

theorem slope_eq (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r)
    (ht : Q ∣ t*n-a) (hQ : IsCoprime Q a) :
    r*(p*t-b) = Q * slope Q p r b t :=
  (Int.mul_ediv_cancel' (cleared he hb ht hQ)).symm

theorem cleared_eq (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r)
    (hk : r*(p*t-b) = Q*k) :
    r^2*(t*n-a) = Q*(q*k + r*l*(m-t)) := by
  linear_combination r*t*he + r*hb + q*hk

theorem left_test (hq : q ≠ 0) (hr : r ≠ 0) (he : r*n = q*p - Q*l)
    (hb : q*b = Q*l*m + a*r) :
    q ∣ m*n-a ↔ r ∣ p*m-b := by
  rw [← mul_dvd_mul_iff_left hr,quotient_eq he hb,mul_comm r q,mul_dvd_mul_iff_left hq]

theorem right_test (hQ : Q ≠ 0) (hr : r ≠ 0) (he : r*n = q*p - Q*l)
    (hb : q*b = Q*l*m + a*r) (hk : r*(p*t-b) = Q*k) :
    Q ∣ t*n-a ↔ r^2 ∣ q*k + r*l*(m-t) := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero 2 hr),cleared_eq he hb hk,
    mul_comm (r^2) Q,mul_dvd_mul_iff_left hQ]

theorem unique_second (hq : q ≠ 0) (he : r*n = q*p - Q*l) (hm : q ∣ m*n-a)
    (hb : q*b = Q*l*m + a*r) : second a q p r n m = b :=
  mul_left_cancel₀ hq ((second_eq he hm).trans hb.symm)

theorem unique_slope (hQ : Q ≠ 0) (hk : r*(p*t-b) = Q*k) : slope Q p r b t = k := by
  rw [slope,hk,Int.mul_ediv_cancel_left _ hQ]

end Amplification

end
end
end Complements
