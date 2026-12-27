module

public import KloostermanComplements.FiberEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Turning a multiplicative cube into two fibers of the same quadratic map -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Spectrum Shifts Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q] {V W : ZMod q → ℂ} {ν : ℝ}

def parabola (d z : ZMod q) := z*(z+d)

def squareMean (V : ZMod q → ℂ) (h k : ZMod q) :=
  𝔼 x, multiplicativeDerivative (multiplicativeDerivative V h) k x

theorem cube_order_three (V : ZMod q → ℂ) :
    gowersNorm 3 V ^ 8 = 𝔼 h, 𝔼 k, ‖squareMean V h k‖^2 := by
  have he := gowersNorm_derivative 1 V
  refine he.trans (expect_congr rfl fun h _ => ?_)
  refine (gowersNorm_derivative 0 _).trans (expect_congr rfl fun k _ => ?_)
  exact congrArg (· ^ (2:ℕ)) (gowersNorm_one _)

theorem shifted_parabola (hm : ∀ x y, V (x*y) = V x * V y) (h d : ZMod q) :
    squareMean V h (h+d) = test V (parabola d) (parabola d h) := by
  refine Fintype.expect_equiv (Equiv.addRight h) _ _ ?_
  intro x
  simp only [Equiv.coe_addRight,multiplicativeDerivative,parabola,star_mul,star_star]
  rw [show (x+h)*(x+h+d)-h*(h+d) = x*(x+(h+d)+h) by ring,hm,hm,
    add_assoc x h d,star_mul]
  ring

theorem mult_cube (hm : ∀ x y, V (x*y) = V x * V y) :
    gowersNorm 3 V ^ 8 = 𝔼 d, 𝔼 h, ‖test V (parabola d) (parabola d h)‖^2 := by
  rw [cube_order_three]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun h _ => ?_
  exact Eq.symm (Fintype.expect_equiv (Equiv.addLeft h) _ _ fun d => by
    rw [Equiv.coe_addLeft,shifted_parabola hm])

def annihilator (x : ZMod q) := univ.filter fun y : ZMod q => x*y = 0

def incidence (q : ℕ) [NeZero q] := 𝔼 x : ZMod q, (#(annihilator x) : ℝ)

theorem parabola_hits (h z : ZMod q) :
    (𝔼 d, if parabola d z = parabola d h then (1:ℝ) else 0) =
      (#(annihilator (z-h)) : ℝ)/q := by
  have he (d : ZMod q) : parabola d z = parabola d h ↔ (z-h)*(z+h+d) = 0 := by
    rw [← sub_eq_zero,parabola,parabola,show z*(z+d)-h*(h+d)=(z-h)*(z+h+d) by ring]
  simp_rw [he]
  refine (Fintype.expect_equiv (Equiv.addLeft (z+h)) _
    (fun u => if (z-h)*u = 0 then (1:ℝ) else 0) (fun d => rfl)).trans ?_
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,← sum_filter]
  simp [annihilator]

theorem parabola_mean (q : ℕ) [NeZero q] :
    (𝔼 d : ZMod q, collisions (parabola d)) = incidence q := by
  simp_rw [collisions_eq]
  rw [expect_comm]
  refine Eq.trans (expect_congr rfl fun h _ => ?_) (Fintype.expect_const (incidence q))
  rw [expect_sum_comm]
  simp_rw [parabola_hits,← sum_div]
  rw [incidence,Fintype.expect_eq_sum_div_card,ZMod.card]
  exact congrArg (fun x : ℝ => x/q) (Fintype.sum_equiv (Equiv.addRight (-h)) _ _
    fun z => by rw [Equiv.coe_addRight,sub_eq_add_neg])

theorem fourier_cube (hv : UnitBound V) (hm : ∀ x y, V (x*y) = V x * V y)
    (hp : ∀ ξ, ‖ft V ξ‖ ≤ ν) :
    gowersNorm 3 V ^ 8 ≤ ν * incidence q := by
  rw [mult_cube hm,← parabola_mean,mul_expect]
  exact expect_le_expect fun d _ => repeated_test hv hp (parabola d)

end LocalCube

end
end
end Complements
