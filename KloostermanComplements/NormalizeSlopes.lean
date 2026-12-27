module

public import KloostermanComplements.FourthMean
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalizing two slopes without changing the Fourier fourth moment -/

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
variable {u v w : ZMod p}

def stretch (d : ZMod p) (F : ZMod p → ℂ) (x : ZMod p) := F (d*x)

omit [NeZero p] in
theorem stretch_unit (hf : UnitBound F) (d : ZMod p) : UnitBound (stretch d F) :=
  fun _ => hf _

theorem ft_stretch [Fact p.Prime] (hd : d ≠ 0) (F : ZMod p → ℂ) (ξ : ZMod p) :
    ft (stretch d F) (d*ξ) = ft F ξ := by
  refine Fintype.expect_equiv (Equiv.mulLeft₀ d hd) _ _ fun x => ?_
  exact congrArg (fun z => F (d*x) * star z) (wave_scale ξ d x).symm

theorem u_two_stretch [Fact p.Prime] (hd : d ≠ 0) (F : ZMod p → ℂ) :
    gowersNorm 2 (stretch d F) = gowersNorm 2 F := by
  have he : gowersNorm 2 F ^ 4 = gowersNorm 2 (stretch d F) ^ 4 := by
    rw [gowers_two,gowers_two]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ _ ?_
    intro ξ
    change _ = ‖ft (stretch d F) (d*ξ)‖^2 * ‖ft (stretch d F) (d*ξ)‖^2
    rw [ft_stretch hd]
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (gowersNorm_nonneg 1 _) he.ge) (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (gowersNorm_nonneg 1 _) he.le)

def triple (F G H : ZMod p → ℂ) (u v w : ZMod p) (m n : ℤ) :=
  𝔼 x, F (x+u*m*n) * G (x+v*m*n) * H (x+w*m*n)

def meanTriple (M N : ℝ) (A B : ℤ → ℂ) (F G H : ZMod p → ℂ) (u v w : ZMod p) :=
  𝔼 m ∈ dyad M, 𝔼 n ∈ dyad N, A m * B n * triple F G H u v w m n

def bilinear (M N : ℝ) (A B : ℤ → ℂ) (F G H : ZMod p → ℂ) (u v w : ZMod p) :=
  (∑ m ∈ dyad M, ∑ n ∈ dyad N, A m * B n * triple F G H u v w m n) / ((M:ℂ)*N)

theorem triple_normal [Fact p.Prime] (hd : d ≠ 0) (ha : d*a = v-u) (hw : w-v = d)
    (F G H : ZMod p → ℂ) (m n : ℤ) :
    triple F G H u v w m n = 𝔼 x, stretch d F x *
      linearPair (stretch d G) (stretch d H) a m n x := by
  symm
  refine Fintype.expect_equiv ((Equiv.mulLeft₀ d hd).trans
    (Equiv.addRight (-(u*(m:ZMod p)*n)))) _ _ fun x => ?_
  change F (d*x) * (G (d*(x+a*m*n))*H (d*(x+(a+1)*m*n))) =
    F (d*x+ -(u*m*n)+u*m*n) * G (d*x+ -(u*m*n)+v*m*n) * H (d*x+ -(u*m*n)+w*m*n)
  rw [← mul_assoc,add_assoc (d*x) (-_),neg_add_cancel,add_zero]
  rw [show d*(x+a*m*n) = d*x+ -(u*m*n)+v*m*n by
    linear_combination (m:ZMod p)*n*ha]
  rw [show d*(x+(a+1)*m*n) = d*x+ -(u*m*n)+w*m*n by
    linear_combination (m:ZMod p)*n*ha - (m:ZMod p)*n*hw]

theorem normalize_triple [Fact p.Prime] (hd : d ≠ 0) (ha : d*a = v-u) (hw : w-v = d)
    (M N : ℝ) (A B : ℤ → ℂ) (F G H : ZMod p → ℂ) :
    meanTriple M N A B F G H u v w =
      block M N A B (stretch d F) (stretch d G) (stretch d H) a := by
  rw [meanTriple,expect_comm,block]
  refine expect_congr rfl fun n _ => ?_
  rw [shortSet,expect_product,mul_expect]
  refine expect_congr rfl fun m _ => ?_
  rw [triple_normal hd ha hw,mul_expect,mul_expect]
  exact expect_congr rfl fun x _ => by simp only [pairedBlock];ring

end Products

end
end
end Complements
