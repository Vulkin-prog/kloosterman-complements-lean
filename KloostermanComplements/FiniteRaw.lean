module

public import KloostermanComplements.PacketCount
public import KloostermanComplements.ApplyColumns
public import KloostermanComplements.FromThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balanced estimate at finite scales with uniform elementary losses -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ}

theorem finite_main (w : Setting) [Fact P.Prime] (hf : Model w.M F f)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32)
    (hc : ColumnEstimate w) :
    ‖main w F‖ ≤ w.Y^2 := by
  have hx := w.xp
  have hy := w.yp
  have hp : 0 < rate w.Y w.scaleU := by rw [rate,Setting.scaleU];positivity
  rw [packet_sum]
  have hh := sum_le_card_nsmul (packets w) (fun p => ‖mass w p F‖)
    (w.x^2*rate w.Y w.scaleU) fun _ h => mass_bound hf hs hu hc h
  rw [nsmul_eq_mul] at hh
  refine (norm_sum_le _ _).trans (hh.trans ((mul_le_mul_of_nonneg_right
    (packet_count w) (by positivity)).trans ?_))
  rw [rate,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by unfold Setting.scaleU;positivity)]
  calc
    _ = w.Y^2*w.x^22002 := by unfold Setting.K;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      rw [Setting.scaleU,← pow_mul]
      exact w.mono (by decide)) (sq_nonneg _)

theorem finite_raw (w : Setting) [Fact P.Prime] {ξ : ℤ → ℂ} (hf : Model w.M F f)
    (hF : ∀ i, ‖F i‖ ≤ 1) (hi : ∀ i, ‖ξ i‖ ≤ 1)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32)
    (hc : ColumnEstimate w) :
    raw w.M w.N w.Q w.a F ξ ≤ w.Y^2/w.x^11 := by
  refine from_three w F ξ hF hi ((finite_main w hf hs hu hc).trans ?_)
  exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := 3)
    (w.xone.trans w.xL))).trans (le_mul_of_one_le_right
      (mul_nonneg (sq_nonneg _) (pow_nonneg w.Lpos.le _)) (one_le_pow₀ w.xone))

end Amplification

end
end
end Complements
