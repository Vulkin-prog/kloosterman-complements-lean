module

public import KloostermanComplements.PowerRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The power bound on the balanced scales in the prime decomposition -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification
open Filter Plane Sampling.Cubes

/-- The parameter used to pass from a square-root scale to the smaller
scale in the proof for primes. All exponents on the right are integers. -/
def frameDegree : ℕ := 5000000000000000000

def frameRange (r M : ℝ) : Prop :=
  r^(frameDegree-1420) ≤ M ∧ M ≤ r^(frameDegree+1420)

def frameDelta : ℝ := 284 / (frameDegree : ℝ)

theorem frame_range {r Y M : ℝ} (hr : 1 ≤ r) (hy : r^frameDegree = Y)
    (hm : frameRange r M) : inRange Y (5*frameDelta) M := by
  have hp := zero_lt_one.trans_le hr
  have he (t : ℝ) : Y^t = r^((frameDegree:ℝ)*t) := by
    rw [Real.rpow_mul hp.le,Real.rpow_natCast,hy]
  constructor
  · refine (he _).trans_le (le_trans ?_ hm.1)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num [frameDegree,frameDelta])
  · refine hm.2.trans (le_trans ?_ (he _).symm.le)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num [frameDegree,frameDelta])

/-- The saving in this normalization is 3124 powers of the small scale.
Only 3000 will be used. -/
theorem frame_power : ∃ D : ℝ, ∀ {r Y : ℝ} {a : ℤ} {M N Q : ℝ}
    {p : ℕ} [Fact p.Prime] {F ξ : ℤ → ℂ} {f : ZMod p → ℂ},
    D ≤ r → 1 ≤ r → r^frameDegree = Y → a ≠ 0 → |(a:ℝ)| ≤ r →
    frameRange r M → frameRange r N → frameRange r Q →
    10*M < p → (p:ℝ) < 20000*M →
    (∀ n, ‖ξ n‖ ≤ 1) → (∀ u, ‖f u‖ ≤ 1) →
    (∀ m : ℤ, 2*|m| < (p:ℤ) → f m = F m) →
    gowersNorm 3 f ≤ Y^(-(140000000/(frameDegree:ℝ))) →
    raw M N Q a F ξ ≤ r^(2*frameDegree-3124) := by
  have hd : 0 < frameDelta := by norm_num [frameDelta,frameDegree]
  have hu : 492800*frameDelta ≤ rho 4/16 := by norm_num [frameDelta,frameDegree,rho]
  obtain ⟨D,hD⟩ := eventually_atTop.1 (power_bound hd hu)
  refine ⟨D,?_⟩
  intro r Y a M N Q p _ F ξ f hD' hr hy ha haa hm hn hq h1 h2 hξ hf he hg
  have hp := zero_lt_one.trans_le hr
  have hYr : r ≤ Y := (le_self_pow₀ hr (by decide : frameDegree ≠ 0)).trans_eq hy
  have heq (t : ℝ) : Y^t = r^((frameDegree:ℝ)*t) := by
    rw [Real.rpow_mul hp.le,Real.rpow_natCast,hy]
  have ham : |(a:ℝ)| ≤ Y^frameDelta := by
    rw [heq]
    exact haa.trans (Real.self_le_rpow_of_one_le hr (by norm_num [frameDelta,frameDegree]))
  have hG : gowersNorm 3 f ≤ Y^(-(492800*frameDelta)) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le (hr.trans hYr) (by
      norm_num [frameDelta,frameDegree]))
  have model : Model M F f := by
    refine ⟨h1,h2,hf,fun m h => he m ?_⟩
    obtain ⟨hl,hu'⟩ := mem_dyad.mp h
    have hm0 := (pow_pos hp _).trans_le hm.1
    have hmp : (0:ℤ) < m := by exact_mod_cast hm0.trans hl
    rw [abs_of_pos hmp]
    have : 2*(m:ℝ) < p := by linarith
    exact_mod_cast this
  have hb := hD Y (hD'.trans hYr) ha ham (frame_range hr hy hm) (frame_range hr hy hn)
    (frame_range hr hy hq) model (fun n _ => hξ n) hG
  refine hb.trans_eq ?_
  rw [heq,show (frameDegree:ℝ)*(2-11*frameDelta) = ((2*frameDegree-3124:ℕ):ℝ) by
    norm_num [frameDegree,frameDelta],Real.rpow_natCast]

end Amplification

end
end
end Complements
