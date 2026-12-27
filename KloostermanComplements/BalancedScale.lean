module

public import KloostermanComplements.FourOnColumn
public import FreeNumerator.PrimeSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balanced ranges, dyadic intervals and uniform elementary losses -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def balanced (Y x M : ℝ) := Y/x^5 ≤ M ∧ M ≤ Y*x^5

def dyad (M : ℝ) := Ioc ⌊M⌋ ⌊2*M⌋

variable {x Y M : ℝ} {a m : ℤ}

theorem mem_dyad : m ∈ dyad M ↔ M < (m:ℝ) ∧ (m:ℝ) ≤ 2*M := by
  rw [dyad,mem_Ioc,Int.floor_lt,Int.le_floor]

structure Setting where
  a : ℤ
  Y : ℝ
  x : ℝ
  M : ℝ
  N : ℝ
  Q : ℝ
  ne : a ≠ 0
  small : |(a:ℝ)| ≤ x
  base : 2^30 ≤ x
  room : x^1000000 ≤ Y
  scale : FreeNumerator.Scale Y x
  mRange : balanced Y x M
  nRange : balanced Y x N
  qRange : balanced Y x Q

namespace Setting
variable (w : Setting)

def L := w.x^1024
def H := w.x^90
def upper := w.Y*w.x^6
def lower := w.Y/w.x^5

theorem xp : 0 < w.x := w.scale.pos
theorem yp : 0 < w.Y := w.scale.xpos

theorem xone : 1 ≤ w.x := w.scale.one
theorem yone : 1 ≤ w.Y := w.scale.xone
theorem two : 2 ≤ w.x := by linarith [w.base]
theorem big : 1000000 ≤ w.x := by linarith [w.base]
theorem mono {n k : ℕ} (h : n ≤ k) : w.x^n ≤ w.x^k := pow_le_pow_right₀ w.xone h
theorem fits {n : ℕ} (h : n ≤ 1000000) : w.x^n ≤ w.Y := (w.mono h).trans w.room
theorem xy : w.x ≤ w.Y := by simpa using w.fits (n := 1) (by decide)
theorem xpow {n : ℕ} (h : 0 < n) : w.x ≤ w.x^n := le_self_pow₀ w.xone h.ne'
theorem Hpos : 0 < w.H := pow_pos w.xp _
theorem Lpos : 0 < w.L := pow_pos w.xp _
theorem Hle : w.H ≤ w.L := w.mono (by decide)
theorem HL : 1 ≤ w.H := one_le_pow₀ w.xone
theorem Lle : w.L ≤ w.Y := w.fits (by decide)
theorem xL : w.x ≤ w.L := w.xpow (by decide)

theorem lower_pos : 0 < w.lower := div_pos w.yp (pow_pos w.xp _)
theorem upper_pos : 0 < w.upper := mul_pos w.yp (pow_pos w.xp _)
theorem lower_le {n : ℕ} (hn : n+5 ≤ 1000000) : w.x^n ≤ w.lower := by
  rw [lower,le_div_iff₀ (pow_pos w.xp _),← pow_add];exact w.fits hn

theorem down (hm : balanced w.Y w.x M) : w.lower ≤ M := hm.1
theorem up (hm : balanced w.Y w.x M) : 2*M ≤ w.upper := calc
  _ ≤ w.x*(w.Y*w.x^5) := mul_le_mul w.two hm.2 (w.lower_pos.le.trans hm.1) w.xp.le
  _ = _ := by unfold upper; ring

theorem bounds (hb : balanced w.Y w.x M) (hm : m ∈ dyad M) :
    w.lower < (m:ℝ) ∧ (m:ℝ) ≤ w.upper :=
  ⟨hb.1.trans_lt (mem_dyad.mp hm).1,(mem_dyad.mp hm).2.trans (w.up hb)⟩

theorem positive (hb : balanced w.Y w.x M) (hm : m ∈ dyad M) : 0 < m := by
  exact_mod_cast w.lower_pos.trans (w.bounds hb hm).1

theorem box_card (hb : balanced w.Y w.x M) :
    ((dyad M).card:ℝ) ≤ w.upper := by
  have hp := w.lower_pos.trans_le hb.1
  have hl := Int.floor_nonneg.mpr hp.le
  have hu := Int.floor_mono (by linarith : M ≤ 2*M)
  rw [dyad,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  exact (sub_le_self _ (by exact_mod_cast hl : (0:ℝ) ≤ ⌊M⌋)).trans ((Int.floor_le _).trans (w.up hb))

theorem tau {z : ℤ} (hz : |(z:ℝ)| ≤ w.Y^256) :
    ((FreeNumerator.signs z).card:ℝ) ≤ w.x^2 := by
  have h : (z.natAbs:ℝ) ≤ w.Y^256 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact hz
  exact (FreeNumerator.card_signs (w.scale.tau h)).trans (by rw [sq];exact mul_le_mul_of_nonneg_right w.two w.xp.le)

end Setting

end Amplification

end
end
end Complements
