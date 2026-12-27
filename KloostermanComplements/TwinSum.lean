module

public import KloostermanComplements.TwinFrequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the separated and the two symmetric contributions -/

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

def cost (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ) (N S : ℝ) :=
  ∑ ξ, ∑ ζ, crossMass G H a h m l ξ ζ N S

def mixed (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ) (N : ℝ) :=
  ∑ n ∈ joint N h, edge G H a h m n * star (edge G H a h l n)

theorem mixed_expand (G H : ZMod p → ℂ) (a : ZMod p) (h m l : ℤ) (N : ℝ) :
    mixed G H a h m l N = ∑ ξ, ∑ ζ, onJoint G H a h m l ξ ζ N := by
  conv_rhs => rw [sum_comm]
  simp only [mixed,edge,star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ζ _ => ?_
  rw [onJoint,mul_sum]
  exact sum_congr rfl fun n _ => by rw [wave_sub,star_mul];ring

theorem signal_double (hg : UnitBound G) (hh : UnitBound H)
    (a : ZMod p) (h m l : ℤ) :
    (∑ ξ, ∑ ζ, ‖signal G H a h m ξ‖ * ‖signal G H a h l ζ‖) ≤ 1 := by
  simp_rw [← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_left (by positivity) (signal_mass hg hh a h m)).trans
    (signal_mass hg hh a h l)

theorem twin_arithmetic {ι : Type*} [Fintype ι] {u v : ℝ} (f g k : ι → ι → ℝ)
    (hu : 0 ≤ u) (hf : ∑ i, ∑ j, f i j ≤ 1) :
    (∑ i, ∑ j, (u * f i j + v * (g i j + k j i))) ≤
      u + v * ((∑ i, ∑ j, g i j) + (∑ i, ∑ j, k i j)) := by
  simp only [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_of_le_one_right hu hf)
    (le_of_eq (congrArg (fun x => v * ((∑ i, ∑ j, g i j) + x)) sum_comm))

theorem mixed_bound (hn : 1 ≤ N) (hs : 0 < S) (hg : UnitBound G) (hh : UnitBound H)
    (a : ZMod p) (h m l : ℤ) :
    (mixed G H a h m l N).re ≤
      N/(2*S) + N * (cost G H a h m l N S + cost G H a h l m N S) := by
  have hn' := zero_lt_one.trans_le hn
  rw [mixed_expand]
  refine le_trans (Complex.re_le_norm _) ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun ξ _ => (norm_sum_le _ _).trans
    (sum_le_sum fun ζ _ => twin_frequency_bound hn hs G H a h m l ξ ζ)).trans ?_
  exact twin_arithmetic (fun ξ ζ => ‖signal G H a h m ξ‖ * ‖signal G H a h l ζ‖)
    (fun ξ ζ => crossMass G H a h m l ξ ζ N S) (fun ζ ξ => crossMass G H a h l m ζ ξ N S)
    (by positivity) (signal_double hg hh a h m l)

end Products

end
end
end Complements
