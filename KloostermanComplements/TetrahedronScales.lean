module

public import KloostermanComplements.TestedBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Room for the three cutoffs at fixed finite parameters -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}
variable {R T : ℕ} [NeZero R] [NeZero T] {d : Den}
variable {E : ℝ}

structure Scales (h p R T : ℕ) (M N S C D : ℝ) : Prop
    extends Resolution p M N S C where
  lower : M*N ≤ C*p
  mn : M ≤ N
  rows : 4*M < h
  tLower : M ≤ 800*T
  tUpper : T ≤ h
  rLower : M ≤ 2*S^3*R
  big : 10^10 ≤ D
  sd : S ≤ D
  cd : C ≤ D
  length : D^1568 ≤ M

def radius (M S E : ℝ) := 80000*E^2*S^3/M^2

namespace Scales
variable (hs : Scales h p R T M N S C D)
include hs

omit [NeZero h] [NeZero p] [NeZero R] [NeZero T] in
theorem one : 1 ≤ D := le_trans (by norm_num) hs.big

omit [NeZero h] [NeZero p] [NeZero R] [NeZero T] in
theorem room : 10^10*D^11 ≤ M := by
  refine le_trans (mul_le_mul_of_nonneg_right hs.big (by have := hs.one;positivity)) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ hs.one (by decide : 12 ≤ 1568)).trans hs.length

omit [NeZero h] [NeZero p] [NeZero R] [NeZero T] in
theorem short (he : D ≤ E) (hu : E ≤ D^4) : 16*M*radius M S E ≤ 1 := by
  have hm := hs.mp
  have hd := zero_lt_one.trans_le hs.one
  have hp := hd.trans_le he
  have ht := zero_lt_one.trans_le hs.scale
  rw [radius,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hi : 16*80000*E^2*S^3 ≤ M := by
    refine le_trans ?_ hs.room
    exact (show 16*80000*E^2*S^3 ≤ 10^10*(D^4)^2*D^3 by
      have := hs.sd
      gcongr;norm_num).trans_eq (by ring)
  nlinarith only [mul_le_mul_of_nonneg_left hi hm.le]

omit [NeZero h] [NeZero p] [NeZero R] [NeZero T] in
theorem width (he : D ≤ E) (hu : E ≤ D^4) : Width p (radius M S E) := by
  have hm := hs.mp
  have ht := zero_lt_one.trans_le hs.scale
  have hd := zero_lt_one.trans_le hs.one
  have hp := hd.trans_le he
  have hc := zero_lt_one.trans_le hs.constant
  have hr : 0 ≤ radius M S E := by unfold radius;positivity
  have ha := hs.one.trans ((le_self_pow₀ hs.one (by decide : 1568 ≠ 0)).trans hs.length)
  refine ⟨?_,by nlinarith only [hs.short he hu,ha,hr,mul_le_mul_of_nonneg_right ha hr]⟩
  have hi : M^2 ≤ E^2*S^3*p := by
    rw [sq]
    refine le_trans (mul_le_mul_of_nonneg_left hs.mn hm.le) (hs.lower.trans ?_)
    exact mul_le_mul_of_nonneg_right ((hs.cd.trans he).trans
      ((le_self_pow₀ (hs.one.trans he) (by decide : 2 ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs.scale)))) (by positivity)
  rw [radius,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [sq_nonneg M]
end Scales

namespace Scales
variable (hs : Scales h p R T M N S C D)
include hs
omit [NeZero h] [NeZero p] [NeZero R] [NeZero T]


theorem ready (he : D ≤ E) (hu : E ≤ D^4) : Ready p R T E (radius M S E) := by
  have hm := hs.mp
  have ht := zero_lt_one.trans_le hs.scale
  have hd := zero_lt_one.trans_le hs.one
  have hp := hd.trans_le he
  have hr : (0:ℝ) < R := pos_of_mul_pos_right (hm.trans_le hs.rLower) (by positivity)
  have ht' : (0:ℝ) < T := by linarith [hs.tLower]
  refine ⟨hs.one.trans he,?_,?_,?_,hs.width he hu⟩
  · have hh := hu.trans (pow_le_pow_right₀ hs.one (by decide : 4 ≤ 11))
    linarith [hs.tLower,hs.room]
  · have hh : 2*S^3*(8192*E^2) ≤ 10^10*D^11 := by
      refine le_trans (show 2*S^3*(8192*E^2) ≤ 2*D^3*(8192*(D^4)^2) by
        have := hs.sd;gcongr) ?_
      linarith [show 0 ≤ D^11 by positivity]
    exact le_of_mul_le_mul_left ((hh.trans hs.room).trans hs.rLower) (by positivity)
  have hh : M^2 ≤ 1600*S^3*(T*R) := by
    exact (le_of_eq (sq M)).trans
      ((mul_le_mul hs.tLower hs.rLower hm.le (by positivity)).trans_eq (by ring))
  rw [radius,div_le_div_iff₀ (by positivity) (by positivity)]
  have hi := mul_le_mul_of_nonneg_left hh (sq_nonneg E)
  linarith [show 0 ≤ E^2*M^2 by positivity]

theorem test_error (hu : (q:ℝ) ≤ 2048*D) (hp : 0 < q) :
    4*M*radius M S D + 4*q*S/N ≤ (D^12/2048)/M := by
  have hm := hs.mp
  have hn := hs.np
  have ht := zero_lt_one.trans_le hs.scale
  have hd := zero_lt_one.trans_le hs.one
  refine le_trans (add_le_add_right (div_le_div_of_nonneg_left (by positivity) hm hs.mn) _) ?_
  have hi : 320000*D^2*S^3+4*q*S ≤ D^12/2048 := by
    have := hs.sd
    refine le_trans (show 320000*D^2*S^3+4*q*S ≤ 320000*D^2*D^3 + 4*(2048*D)*D by gcongr) ?_
    have he := mul_le_mul_of_nonneg_right hs.big (show 0 ≤ D^5 by positivity)
    rw [← pow_succ'] at he
    have hf := pow_le_pow_right₀ hs.one (by decide : 6 ≤ 12)
    change 10^10*D^5 ≤ D^6 at he
    rw [le_div_iff₀ (by norm_num)]
    linarith [pow_le_pow_right₀ hs.one (by decide : 2 ≤ 5),show 0 ≤ D^5 by positivity]
  exact le_trans (le_of_eq (by unfold radius;field_simp;ring)) (div_le_div_of_nonneg_right hi hm.le)

end Scales

end Spectrum

end
end
end Complements
