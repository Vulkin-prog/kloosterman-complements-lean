module

public import KloostermanComplements.DoubleCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Correlations between two translated pairs of functions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {M N S C : ℝ} {a d ℓ β ξ : ZMod p}
  {m n h : ℤ} {F G H : ZMod p → ℂ} {A B : ℤ → ℂ}

def linearPair (G H : ZMod p → ℂ) (a : ZMod p) (m n : ℤ) (x : ZMod p) :=
  G (x+a*m*n) * H (x+(a+1)*m*n)

def backward (G : ZMod p → ℂ) (a : ZMod p) (h m : ℤ) (ξ : ZMod p) :=
  ft (derivative G (a*h) m) (-ξ)

def forward (H : ZMod p → ℂ) (a : ZMod p) (h m : ℤ) (ξ : ZMod p) :=
  ft (derivative H ((a+1)*h) m) ξ

def signal (G H : ZMod p → ℂ) (a : ZMod p) (h m : ℤ) (ξ : ZMod p) :=
  backward G a h m ξ * forward H a h m ξ

def edge (G H : ZMod p → ℂ) (a : ZMod p) (h m n : ℤ) :=
  ∑ ξ, signal G H a h m ξ * wave ((m:ZMod p)*ξ) (n:ZMod p)

theorem ft_conjugate (F : ZMod p → ℂ) (ξ : ZMod p) :
    ft (star F) ξ = star (ft F (-ξ)) := by
  simp only [ft,Pi.star_apply,wave_neg,star_star,← expect_star]
  exact expect_congr rfl fun x _ => by rw [star_mul,mul_comm]

theorem unstarred (F G : ZMod p → ℂ) (m n : ℤ) :
    (𝔼 x, F x*G (x+(m:ZMod p)*(n:ZMod p))) =
      ∑ ξ, (ft F (-ξ)*ft G ξ) * wave ((m:ZMod p)*ξ) (n:ZMod p) := by
  have he := pairing (fun x => G (x+(m:ZMod p)*(n:ZMod p))) (star F)
  simp only [Pi.star_apply,star_star,ft_shift,ft_conjugate] at he
  refine Eq.trans (expect_congr rfl fun x _ => mul_comm _ _) (he.trans ?_)
  exact sum_congr rfl fun ξ _ => by
    rw [show wave ξ ((m:ZMod p)*n) = wave ((m:ZMod p)*ξ) (n:ZMod p) by
      unfold wave;congr 1;ring]
    ring

theorem pair_diff (G H : ZMod p → ℂ) (a : ZMod p) (h m n : ℤ) :
    (𝔼 x, linearPair G H a m (n+h) x*star (linearPair G H a m n x)) = edge G H a h m n := by
  unfold edge signal backward forward
  rw [← unstarred]
  refine Fintype.expect_equiv (Equiv.addRight (a*(m:ZMod p)*(n:ZMod p))) _ _ ?_
  intro x
  simp only [Equiv.coe_addRight,linearPair,Int.cast_add,derivative,deltaPlus,star_mul]
  rw [show x+a*m*(n+h : ZMod p) = x+a*m*n+a*h*m by ring,
      show x+(a+1)*m*(n+h : ZMod p) = x+a*m*n+m*n+(a+1)*h*m by ring,
      show x+(a+1)*m*n = x+a*m*n+m*n by ring]
  ring

theorem back_square (hg : UnitBound G) (a : ZMod p) (h m : ℤ) :
    ∑ ξ, ‖backward G a h m ξ‖^2 ≤ 1 := by
  refine le_trans (le_of_eq ?_) (mass (derivative_unit hg (a*(h:ZMod p)) m))
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

theorem forward_square (hh : UnitBound H) (a : ZMod p) (h m : ℤ) :
    ∑ ξ, ‖forward H a h m ξ‖^2 ≤ 1 := mass (derivative_unit hh ((a+1)*(h:ZMod p)) m)

theorem signal_mass (hg : UnitBound G) (hh : UnitBound H) (a : ZMod p) (h m : ℤ) :
    ∑ ξ, ‖signal G H a h m ξ‖ ≤ 1 := by
  simp only [signal,norm_mul]
  apply le_of_sq_le_sq _ zero_le_one
  exact (sum_mul_sq_le_sq_mul_sq univ (fun ξ => ‖backward G a h m ξ‖)
    (fun ξ => ‖forward H a h m ξ‖)).trans ((mul_le_mul (back_square hg a h m)
      (forward_square hh a h m) (by positivity) zero_le_one).trans_eq (by ring))

end Products

end
end
end Complements
