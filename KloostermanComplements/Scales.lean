module

public import KloostermanComplements.FiniteBound
public import KloostermanComplements.AvoidPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conditions on the exponents and the selection of the auxiliary prime -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

/-- The box has radius at most twice Y^(1+h) and separation at least
Y^(1-h). The auxiliary prime is of order Y^a. -/
structure Scales (r : ℕ) where
  a : ℝ
  b : ℝ
  h : ℝ
  w : ℝ
  n : ℕ
  σ : ℝ
  κ : ℝ
  alo : 1/3 ≤ a
  ahi : a ≤ 1/2
  period : b ≤ a
  width : 0 ≤ h
  step : 0 ≤ w
  saving : 0 < σ
  phase : σ+2*w+4*h ≤ κ
  shift : b+1/12+2*a+a*invOrder r ≤ 1+h
  separated : 2*w+2*h+σ ≤ a*invOrder r/2
  aligned : w+5*(w*n)+2*h+σ ≤ a/2
  short : 2*h+σ ≤ 2*(w*n)

variable {r p d : ℕ} {Y : ℝ}

theorem invOrder_le (hr : 0 < r) : invOrder r ≤ 1/4 := by
  have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr
  rw [invOrder,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by simpa using H)

namespace Scales
variable (E : Scales r)

def outer (Y : ℝ) := 2*Y^(1+E.h)
def separation (Y : ℝ) := Y^(1-E.h)
def ratio (Y : ℝ) := Y^E.w

theorem k_pos : 0 < E.κ := by linarith [E.phase,E.saving,E.width,E.step]

theorem blocked : 2*E.h+E.σ ≤ E.a := by
  have he := mul_nonneg E.step (Nat.cast_nonneg E.n)
  linarith [E.aligned,E.step,E.alo]

theorem outer_large (hy : 1 ≤ Y) : Y ≤ E.outer Y := by
  have he : Y ≤ Y^(1+E.h) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hy (show 1 ≤ 1+E.h by linarith [E.width])
  unfold outer
  linarith

theorem ratio_large (hy : 1 ≤ Y) : 1 ≤ E.ratio Y :=
  Real.one_le_rpow hy E.step

theorem choose {z : ℤ} (hy : 1 < Y) (hz : z ≠ 0) (hk : |(z:ℝ)| ≤ Y^(2-E.κ)) :
    ∃ p : ℕ, p.Prime ∧ Y^E.a < (p:ℝ) ∧ (p:ℝ) ≤ 64*Y^E.a ∧ ((z:ZMod p) ≠ 0) := by
  have h : |(z:ℝ)| < (Y^E.a)^6 := by
    rw [← Real.rpow_mul_natCast (by linarith)]
    refine hk.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hy ?_)
    push_cast
    linarith [E.alo,E.k_pos]
  obtain ⟨p,hp,h₁,h₂,hn⟩ := avoiding 6
    (Real.one_le_rpow hy.le (by linarith [E.alo] : 0 ≤ E.a)) hz h
  exact ⟨p,hp,h₁,by norm_num at h₂; exact h₂,mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn⟩

theorem large_mod [NeZero d] (hy : 1 ≤ Y) (hp : Y^E.a < (p:ℝ))
    (hd : (d:ℝ) ≤ Y^E.b) : (d:ZMod p) ≠ 0 := by
  have he := (hd.trans (Real.rpow_le_rpow_of_exponent_le hy E.period)).trans_lt hp
  exact fun g => he.not_ge (Nat.cast_le.mpr
    (Nat.le_of_dvd (NeZero.pos d) ((ZMod.natCast_eq_zero_iff _ _).mp g)))

theorem large_box (hy : 4096 ≤ Y) (hp : (p:ℝ) ≤ 64*Y^E.a) :
    (p:ℝ) ≤ E.outer Y := by
  have hy' : 1 ≤ Y := by linarith
  have hs : 64 ≤ √Y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : Y^E.a ≤ √Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy' E.ahi
  exact (hp.trans (mul_le_mul hs he (by positivity) (Real.sqrt_nonneg _))).trans
    ((Real.mul_self_sqrt (by linarith : 0 ≤ Y)).le.trans (E.outer_large hy'))

end Scales

end Plane

end
end
end Complements
