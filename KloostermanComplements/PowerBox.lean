module

public import KloostermanComplements.Tags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform polynomial bounds for the short labels and their products -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def Cap (T : ℝ) (n : ℕ) (z : ℤ) := |(z:ℝ)| ≤ T^n

namespace Cap

variable {a b : ℤ} {T U : ℝ} {n m : ℕ}

theorem top (h : Cap T n a) : |(a:ℝ)| ≤ T^n := h

theorem mul (ha : Cap T n a) (hb : Cap T m b) : Cap T (n+m) (a*b) := by
  rw [Cap,Int.cast_mul,abs_mul,pow_add]
  exact mul_le_mul ha.top hb.top (abs_nonneg _) ((abs_nonneg _).trans ha.top)

theorem neg (ha : Cap T n a) : Cap T n (-a) := by
  rwa [Cap,Int.cast_neg,abs_neg]

theorem weaken (ha : Cap T n a) (ht : 1 ≤ T) (h : n ≤ m) : Cap T m a :=
  ha.top.trans (pow_le_pow_right₀ ht h)

theorem raise (ha : Cap T n a) (ht : 0 ≤ T) (h : T ≤ U) : Cap U n a :=
  ha.top.trans (pow_le_pow_left₀ ht h _)

theorem plus (ha : Cap T n a) (hb : Cap T n b) (ht : 2 ≤ T) : Cap T (n+1) (a+b) := by
  rw [Cap,Int.cast_add,pow_succ]
  refine (abs_add_le ..).trans ((add_le_add ha.top hb.top).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans ha.top)

theorem sub (ha : Cap T n a) (hb : Cap T n b) (ht : 2 ≤ T) : Cap T (n+1) (a-b) := by
  rw [sub_eq_add_neg];exact ha.plus hb.neg ht

end Cap

namespace Setting
variable (w : Setting)

def K := w.x^1100

theorem Ktwo : 2 ≤ w.K := w.two.trans (w.xpow (by decide))
theorem Kone : 1 ≤ w.K := by linarith [w.Ktwo]
theorem Kpos : 0 < w.K := zero_lt_one.trans_le w.Kone
theorem KY : w.K ≤ w.Y := w.fits (by decide)
theorem Ytwo : 2 ≤ w.Y := w.two.trans w.xy

theorem cap_a : Cap w.K 1 w.a := by
  rw [Cap,pow_one];exact w.small.trans (w.xpow (by decide))

end Setting

variable {w : Setting} {z : Duo} {e : Link} {a : Atom} {n : ℕ} {u : ℤ}

theorem Cap.final (hu : Cap w.Y n u) (hn : n ≤ 256) : |(u:ℝ)| ≤ w.Y^256 :=
  (hu.weaken w.yone hn).top

theorem Cap.over (hu : Cap w.K n u) : Cap w.Y n u := hu.raise w.Kpos.le w.KY

theorem Admits.cap_p (h : Admits w a) : Cap w.K 1 a.p := by
  rw [Cap,pow_one,abs_of_pos (w.Lpos.trans h.psize.1)]
  refine (w.pool_short h.p).trans ?_
  rw [Setting.L,← pow_succ'];exact w.mono (by decide)

theorem Admits.cap_m (h : Admits w a) : Cap w.Y 2 a.m := by
  rw [Cap,abs_of_pos (w.lower_pos.trans h.msize.1)]
  exact h.msize.2.trans w.upper_y

theorem Linked.cap_r (h : Linked w e) : Cap w.K 1 (ratio e) := by
  rw [Cap,pow_one]
  refine h.ratio_size.trans ?_
  rw [Setting.L,← pow_add];exact w.mono (by decide)

theorem Linked.cap_k (h : Linked w e) : Cap w.K 2 (offset w e) := by
  refine h.offset_size.trans ?_
  rw [Setting.K,Setting.L,← pow_mul,← pow_mul,← pow_add]
  exact w.mono (by decide)

theorem Linked.cap_b (h : Linked w e) : Cap w.Y 4 (companion w e) := by
  rw [Cap,abs_of_pos (by exact_mod_cast h.companion_pos)]
  have hy := w.yp
  have hm := w.lower_pos.trans_le w.mRange.1
  have hl := w.Lpos
  calc
    _ ≤ 257*w.L*w.M := h.companion_size.2
    _ ≤ w.Y*w.Y*w.Y^2 := by
      have ha : 257 ≤ w.Y := le_trans (by linarith [w.big]) w.xy
      have hb := w.Lle
      have hc : w.M ≤ w.Y^2 := (by linarith [w.up w.mRange,w.upper_y])
      gcongr
    _ = _ := by ring

theorem Twice.cap_d (h : Twice w z) : Cap w.K 1 (minor w z) := by
  rw [Cap,pow_one]
  refine h.minor_size.trans ?_
  rw [Setting.L,← pow_add];exact w.mono (by decide)

end Amplification

end
end
end Complements
