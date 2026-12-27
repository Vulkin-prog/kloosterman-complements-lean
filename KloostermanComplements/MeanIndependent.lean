module

public import KloostermanComplements.WindowJensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying the independent three-step bound on average -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p] [NeZero T] [NeZero R]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {U : ℝ} {ℓ : ZMod p}

def energyCost (C : ℝ) := tetraCost C * (1+√(1+100000000*C^4))

theorem energyCost_positive (hc : 1 ≤ C) : 0 < energyCost C :=
  mul_pos (tetraCost_pos hc) (by positivity)

theorem clean_energy (hc : 1 ≤ C) (hd : 0 < D) (hs : 0 < S)
    (hz : D^30*S^6 ≤ Z) (hb : D^30*S^8 ≤ B) :
    tetraCost C * (1/D + D^14*S^3*√(1/Z+100000000*C^4*S^2/B)) ≤ energyCost C/D := by
  have ht := zero_lt_one.trans_le hc
  have ha := tetraCost_pos hc
  have he : 1/Z + 100000000*C^4*S^2/B ≤ (1+100000000*C^4)/(D^15*S^3)^2 := by
    refine le_trans (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) hz)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hb)) ?_
    exact le_of_eq (by field_simp;ring)
  have hi := Real.sqrt_le_sqrt he
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)] at hi
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hi (show 0 ≤ D^14*S^3 by positivity)) _) ha.le) ?_
  unfold energyCost
  exact le_of_eq (by field_simp;ring)

theorem independent_mean [Fact p.Prime] (hp : Packets p M N S C B Q)
    (hs : Scales h p R T M N S C D)
    (hz : D^12 ≤ Z) (hz' : Z ≤ D^32) (hq : D*Z^37 ≤ Q)
    (hzl : D^30*S^6 ≤ Z) (hb : D^30*S^8 ≤ B)
    (hℓ : ℓ ≠ 0) (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ)
    (hu : M ≤ U) (hU : 32*U ≤ p) :
    (𝔼 i ∈ Plane.axis (2*N), hMean T R 0 (screen h M N S (b i) g (ℓ*i)) U) ≤
      energyCost C/D := by
  let V (i : ℤ) := screen h M N S (b i) g (ℓ*i)
  let A (i y : ℤ) := Shifts.independent (Shifts.slope (R := R) h T 0) (shifted (V i) y)
  let E (i y : ℤ) := arcEnergy M N S Q (shifted (V i) y)
  have hd := zero_lt_one.trans_le hs.one
  have ht := zero_lt_one.trans_le hp.scale.one
  have hzp := lt_of_lt_of_le (by positivity) hz
  have hu' := axis_live (show 1 ≤ U by linarith [hp.hm])
  have he := energy_average hp hℓ hg hf b hs.rows hu hU
  have hA (i y : ℤ) : A i y ≤ tetraCost C*(1/D+D^14*S^3*√(1/Z+E i y)) :=
    optimized hs hz hz' hq (localized hp.window M (b i) g (ℓ*i) y)
      (shifted_unit (screen_unit hp.window hg h M (b i) (ℓ*i)) y) 0
  exact (double_bound (axis_live (by linarith [hp.hm,hp.mn])) hu'
    (tetraCost_pos hp.hc).le (by positivity) (by positivity)
    (fun _ _ => arc_nn) he hA).trans (clean_energy hp.hc hd ht hzl hb)

end Products

end
end
end Complements
