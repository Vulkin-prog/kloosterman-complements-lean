module

public import KloostermanComplements.Periods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The height bounds for the axes and their denominators -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

namespace Setting
variable (w : Setting)

def height := w.K^28

theorem htwo : 2 ≤ w.height := w.Ktwo.trans (le_self_pow₀ w.Kone (by decide))
theorem hone : 1 ≤ w.height := by linarith [w.htwo]
theorem hpos : 0 < w.height := zero_lt_one.trans_le w.hone
theorem hpower : w.height = w.x^30800 := by rw [height,K,← pow_mul]
theorem hle {n : ℕ} (h : n ≤ 28) : w.K^n ≤ w.height :=
  pow_le_pow_right₀ w.Kone h

end Setting

variable {w : Setting} {v : Tag} {D : ℤ}

namespace Valid
variable (h : Valid w D v)
include h

theorem base_bound : size (v.base w.a) ≤ w.K^2 :=
  max_le (w.cap_a.mul h.ratio').top (w.cap_a.neg.mul h.ratio).top

theorem alpha_bound : size (v.α w.a D) ≤ w.K^5 := by
  have ha := ((h.ratio.mul h.ell).mul h.minor).weaken w.Kone (by decide : 3 ≤ 4)
  have hb : Cap w.K 4 (v.one.k*w.a*v.two.r) := (h.k.mul w.cap_a).mul h.ratio'
  have hc : Cap w.K 4 (-v.one.k*w.a*v.one.r) := (h.k.neg.mul w.cap_a).mul h.ratio
  exact max_le (ha.plus hb w.Ktwo).top (hc.weaken w.Kone (by decide : 4 ≤ 5)).top

theorem beta_bound : size (v.β w.a D) ≤ w.K^5 := by
  have ha := ((h.ratio'.mul h.ell).mul h.minor).weaken w.Kone (by decide : 3 ≤ 4)
  have hb : Cap w.K 4 (v.two.k*w.a*v.two.r) := (h.k'.mul w.cap_a).mul h.ratio'
  have hc : Cap w.K 4 (v.two.k*w.a*v.one.r) := (h.k'.mul w.cap_a).mul h.ratio
  exact max_le (hb.weaken w.Kone (by decide : 4 ≤ 5)).top (ha.sub hc w.Ktwo).top

theorem den_bound : Cap w.K 4 (v.leftDen D) :=
  ((h.ratio.mul h.prime).mul h.ell).mul h.minor

theorem den'_bound : Cap w.K 4 (v.rightDen D) :=
  ((h.ratio'.mul h.prime').mul h.ell).mul h.minor

end Valid

end Amplification

end
end
end Complements
