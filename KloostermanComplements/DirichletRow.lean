module

public import KloostermanComplements.CircleError
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A rational direction and its integral level sets on an affine Bohr set -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

structure Approximates (M u : ℝ) (p q : ℤ) : Prop where
  pos : 0 < q
  upper : (q:ℝ) ≤ 16*M
  cop : IsCoprime q p
  err : |q*u-p| * (16*M) ≤ 1

structure Hits (M u v w : ℝ) (a : ℤ) : Prop where
  loc : |(a:ℝ)| ≤ 2*M
  near : Near (u*a+v) w

def level (u v : ℝ) (p q a : ℤ) : ℤ := p*a-q*round (u*a+v)

variable {M D u v w : ℝ} {a b p q : ℤ} {s : Finset ℤ}

theorem rational_direction (hm : 1 ≤ M) (u : ℝ) :
    ∃ p q, Approximates M u p q := by
  have hp : 0 < M := by linarith
  let n := ⌊16*M⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (by linarith)
  obtain ⟨r,hr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le u hn
  have ht := Nat.lt_floor_add_one (16*M)
  have hc : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  refine ⟨r.num,r.den,by exact_mod_cast r.den_pos,?_,?_,?_⟩
  · rw [Int.cast_natCast]
    exact (Nat.cast_le.mpr hd).trans (Nat.floor_le (by positivity))
  · rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm,Int.gcd_def,Int.natAbs_natCast]
    exact r.reduced
  · have hb := (le_div_iff₀ (by positivity)).mp hr
    rw [Int.cast_natCast,show (r.den:ℝ)*u-r.num = (u-(r:ℝ))*r.den by
      rw [Rat.cast_def];field_simp,abs_mul,abs_of_pos hc]
    refine le_trans ?_ hb
    rw [mul_assoc,mul_comm (r.den:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.le hc.le) (abs_nonneg _)

theorem level_dvd (hq : Approximates M u p q) (he : level u v p q a = level u v p q b) :
    q ∣ a-b := by
  apply hq.cop.dvd_of_dvd_mul_left
  refine ⟨round (u*a+v)-round (u*b+v),?_⟩
  unfold level at he
  linarith

theorem level_error (hq : Approximates M u p q) (ha : Hits M u v w a) :
    |(level u v p q a:ℝ)+q*v| ≤ 1/8+(q:ℝ)*w := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have he : |(u*a+v)-round (u*a+v)| ≤ w := near_iff.mp ha.near
  rw [level,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    show (p:ℝ)*a-q*round (u*a+v)+q*v = (p-q*u)*a+q*((u*a+v)-round (u*a+v)) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left ha.loc (abs_nonneg _)).trans (by linarith [hq.err])
  · rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left he hp.le

theorem level_width (hq : Approximates M u p q) (ha : Hits M u v w a) (hb : Hits M u v w b) :
    |(level u v p q a:ℝ)-level u v p q b| ≤ 1/4+2*(q:ℝ)*w := by
  have hh := abs_sub ((level u v p q a:ℝ)+q*v) ((level u v p q b:ℝ)+q*v)
  rw [add_sub_add_right_eq_sub] at hh
  linarith [level_error hq ha,level_error hq hb]

end Rows

end
end
end Complements
