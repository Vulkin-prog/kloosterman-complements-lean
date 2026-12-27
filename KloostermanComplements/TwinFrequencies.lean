module

public import KloostermanComplements.OverlappingInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A symmetric bound for two close frequencies -/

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

def onJoint (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ)
    (ξ ζ : ZMod p) (N : ℝ) :=
  signal G H a h m ξ * star (signal G H a h l ζ) *
    ∑ n ∈ joint N h, wave ((m:ZMod p)*ξ-(l:ZMod p)*ζ) (n:ZMod p)

def crossMass (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ)
    (ξ ζ : ZMod p) (N S : ℝ) :=
  ‖backward G a h m ξ‖^2 * (if ζ ∈ disk p (S/N) (frac ((m:ZMod p)*ξ)) l
    then ‖forward H a h l ζ‖^2 else 0)

theorem crossMass_nn (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ)
    (ξ ζ : ZMod p) (N S : ℝ) : 0 ≤ crossMass G H a h m l ξ ζ N S := by
  unfold crossMass
  split <;> positivity

theorem twin_membership {l : ℤ} {ζ : ZMod p}
    (hne : Near (frac ((m:ZMod p)*ξ-(l:ZMod p)*ζ)) (S/N)) :
    ξ ∈ disk p (S/N) (frac ((l:ZMod p)*ζ)) m ∧
    ζ ∈ disk p (S/N) (frac ((m:ZMod p)*ξ)) l := by
  have he := (swap_near (mod_sub _ _)).mp hne
  refine ⟨mem_disk.mpr ((move_near (mod_mul m ξ) _).mp he),
    mem_disk.mpr ((move_near (mod_mul l ζ) _).mp ?_)⟩
  obtain ⟨k,hk⟩ := he
  refine ⟨-k,?_⟩
  rw [Int.cast_neg,show frac ((l:ZMod p)*ζ) - frac ((m:ZMod p)*ξ) - -↑k =
    -(frac ((m:ZMod p)*ξ) - frac ((l:ZMod p)*ζ) - ↑k) by ring,abs_neg]
  exact hk

theorem twin_frequency_bound (hn : 1 ≤ N) (hs : 0 < S)
    (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ) (ξ ζ : ZMod p) :
    ‖onJoint G H a h m l ξ ζ N‖ ≤
      N/(2*S) * (‖signal G H a h m ξ‖ * ‖signal G H a h l ζ‖) +
      N * (crossMass G H a h m l ξ ζ N S + crossMass G H a h l m ζ ξ N S) := by
  have hn' := zero_lt_one.trans_le hn
  rw [onJoint,norm_mul,norm_mul,norm_star]
  by_cases hx : Near (frac ((m:ZMod p)*ξ-(l:ZMod p)*ζ)) (S/N)
  · obtain ⟨hξ,hζ⟩ := twin_membership hx
    refine le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (joint_small hn h _) (by positivity)).trans ?_)
    rw [crossMass,crossMass,ite_eq_left hζ,ite_eq_left hξ]
    simp only [signal,norm_mul]
    nlinarith only [mul_nonneg hn'.le (sq_nonneg
      (‖backward G a h m ξ‖*‖forward H a h l ζ‖ -
       ‖backward G a h l ζ‖*‖forward H a h m ξ‖))]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hn'.le (add_nonneg
    (crossMass_nn _ _ _ _ _ _ _ _ _ _) (crossMass_nn _ _ _ _ _ _ _ _ _ _)))
  exact (mul_le_mul_of_nonneg_left (joint_off hn hs h hx) (by positivity)).trans_eq (mul_comm _ _)

end Products

end
end
end Complements
