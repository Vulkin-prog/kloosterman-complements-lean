module

public import KloostermanComplements.ResidueCost
public import FreeNumerator.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing primitivity on a finite set of nonzero columns -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open ArithmeticFunction
open scoped Moebius

variable {S : ℝ} {x : Point} {s : Finset Point} {b : ℕ}

def content (x : Point) := x.1.gcd x.2

theorem content_pos (hx : x ≠ 0) : 0 < content x := by
  apply Nat.pos_of_ne_zero
  intro he
  obtain ⟨hl,hr⟩ := Int.gcd_eq_zero_iff.mp he
  exact hx (Prod.ext hl hr)

theorem divides_iff : b ∣ content x ↔ (b:ℤ) ∣ x.1 ∧ (b:ℤ) ∣ x.2 := by
  rw [content,Int.gcd_eq_natAbs,Nat.dvd_gcd_iff,Int.natCast_dvd,Int.natCast_dvd]

theorem divides_split (h : b ∣ content x) : ∃ y : Point, (b:ℤ) • y = x := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩⟩ := divides_iff.mp h
  exact ⟨(a,c),Prod.ext ha.symm hc.symm⟩

theorem size_multiple (b : ℕ) (y : Point) :
    size ((b:ℤ) • y) = b * size y := by rw [size_mul]; simp

theorem divides_le (h : b ∣ content x) (hx : x ≠ 0) : (b:ℝ) ≤ size x := by
  obtain ⟨y,rfl⟩ := divides_split h
  rw [size_multiple]
  have hy : y ≠ 0 := by rintro rfl; simp at hx
  exact le_mul_of_one_le_right (by positivity) (size_one hy)

def divisible (s : Finset Point) (b : ℕ) := s.filter fun x => b ∣ content x

theorem divisible_card (hs : s ⊆ square S) (hb : 0 < b) (h : (b:ℝ) ≤ S) :
    ((divisible s b).card:ℝ) ≤ 9 * (S/b)^2 := by
  have hp : (0:ℝ) < b := by positivity
  refine le_trans ?_ (square_size ((one_le_div hp).mpr h))
  apply Nat.cast_le.mpr
  refine card_le_card_of_surjOn (fun y => (b:ℤ) • y) ?_
  intro x hx
  obtain ⟨hsx,hbx⟩ := mem_filter.mp hx
  obtain ⟨y,rfl⟩ := divides_split hbx
  refine ⟨y,size_le.mp ?_,rfl⟩
  rw [le_div_iff₀' hp,← size_multiple]
  exact size_le.mpr (hs hsx)

theorem Tests.divisible {B : ℝ} {F : Point → ℂ} (h : Tests s F B) (hb : 0 < b) :
    Tests (Columns.divisible s b) F B := by
  let _ : NeZero b := ⟨hb.ne'⟩
  have H := (h.modular (1,0) (0:ZMod b)).modular (0,1) (0:ZMod b)
  convert H using 1
  ext x
  rw [Columns.divisible,mem_filter,mem_filter,mem_filter,divides_iff]
  simp [dot,ZMod.intCast_zmod_eq_zero_iff_dvd,and_assoc]

theorem small_divisors (hs : s ⊆ square S) (hn : ∀ x ∈ s, x ≠ 0) (x : Point) (hx : x ∈ s) :
    ((Icc 1 ⌊S⌋₊).filter fun b => b ∣ content x) = (content x).divisors := by
  ext b
  rw [mem_filter,mem_Icc,Nat.mem_divisors]
  have hp := content_pos (hn x hx)
  exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
    Nat.le_floor ((divides_le h.1 (hn x hx)).trans (size_le.mpr (hs hx)))⟩,h.1⟩⟩

theorem remove_primitive (hs : s ⊆ square S) (hn : ∀ x ∈ s, x ≠ 0) (F : Point → ℂ) :
    ∑ x ∈ visible s, F x =
      ∑ b ∈ Icc 1 ⌊S⌋₊, (μ b : ℂ) * ∑ x ∈ divisible s b, F x := by
  simp only [visible,divisible,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := Icc _ _)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter,← sum_mul,small_divisors hs hn x hx,FreeNumerator.mu_divisors]
  by_cases h : x.1.gcd x.2 = 1 <;> simp [primitive,Int.isCoprime_iff_gcd_eq_one,content,h]

end Columns

end Plane

end
end
end Complements
