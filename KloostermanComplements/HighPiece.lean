module

public import KloostermanComplements.HighBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform estimate for one sparse atom at the origin -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

omit [NeZero p] in
theorem block_room (w : BlockSize p l d n m) (b : Budget p R A K Q T)
    (hr : l*d ≤ R) (ht : |t| ≤ T) :
    4* |t| *A^3 < m ∧ (d:ℝ)*T^2 ≤ m ∧ 1+log m ≤ Q ∧ (d.divisors.card:ℝ) ≤ Q := by
  have hl := NeZero.pos l
  have hd := NeZero.pos d
  have hm := NeZero.pos m
  have hL : 0 < (l:ℝ) := by positivity
  have ha := zero_lt_one.trans_le b.scale
  have hlr : (l:ℝ) ≤ R := by
    exact_mod_cast (show l ≤ R from le_trans (by simpa using Nat.mul_le_mul_left l hd) hr)
  have he : (p:ℝ) ≤ 2*((l:ℝ)*m) := by exact_mod_cast w.lower
  have hi : m ≤ p := le_trans (by simpa using Nat.mul_le_mul_right m hl) w.fit
  have hu : d ≤ R := le_trans (by simpa using Nat.mul_le_mul_right d hl) hr
  refine ⟨?_,?_,?_,b.divisors d (mem_Icc.mpr ⟨hd,by have := b.size;omega⟩)⟩
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(l:ℝ))
    calc
      _ = 8*(l:ℝ)* |t| *A^3 := by ring
      _ ≤ 8*(R:ℝ)*T*A^3 := by gcongr
      _ < p := b.step
      _ ≤ 2*(l*m) := he
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(l:ℝ))
    calc
      _ = 2*((l:ℝ)*d)*T^2 := by ring
      _ ≤ 2*(R:ℝ)^2*T^2 := by rw [sq (R:ℝ)];gcongr
      _ ≤ p := b.room
      _ ≤ 2*(l*m) := he
      _ = _ := by ring
  exact le_trans (add_le_add le_rfl (Real.log_le_log (by positivity : (0:ℝ) < m)
    (Nat.cast_le.mpr hi))) b.logs

theorem one_high (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (hv : Interior A K V) (hs : Front V) (hχ : χ.IsPrimitive)
    (hr : l*d ≤ R) (ht : |t| ≤ T) (hh : Z ≤ d ∨ Z ≤ |t|)
    (hf : Front F) (hb : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖insertAt 3 (piece l χ V t) F‖ ≤ (1/l) * (3*Q*Z^(-(1/16):ℝ)*B^7) := by
  obtain ⟨m,hm,n,w⟩ := block_size ((Nat.mul_le_mul_left 8 hr).trans b.size)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := block_room w b hr ht
  have hq := zero_lt_one.trans_le b.norm
  have hp := zero_lt_one.trans_le hz
  have he := high_power w.divides hχ (sub_interior w hv hs t) h₁ Z hz hh
  have hu := high_error b.norm b.weight b.scale b.start hz hZ ht h₄
    (by exact_mod_cast (NeZero.pos m : 1 ≤ m))
    (by exact_mod_cast (NeZero.pos d : 1 ≤ d)) h₂ h₃
  refine (sparse_transfer w hv hs hf hb hF t χ).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity) (he.trans hu))
    (by positivity)) (by positivity)

end Mellin

end
end
end Complements
