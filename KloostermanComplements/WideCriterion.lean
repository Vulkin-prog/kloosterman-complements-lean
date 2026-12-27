module

public import KloostermanComplements.TotalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying the raw estimate simultaneously on both dyads -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
open FreeNumerator (Segment Logs phase)
variable {t s x y z τ ρ ν : ℝ}


def RawBound (Y : ℝ) : Prop :=
  ∀ {a : ℤ} {M N Q : ℝ}, a ≠ 0 → |(a:ℝ)| ≤ Y^step →
    inRange Y (5*step) M → inRange Y (5*step) N → inRange Y (5*step) Q →
    RawCriterion M N Q (Y^(-(492800*step))) (Y^(2-11*step)) a

theorem raw_eventual : ∀ᶠ Y in atTop, RawBound Y := by
  filter_upwards [show ∀ᶠ Y : ℝ in atTop, _ from
    power_bound step_pos (by norm_num [step,base,rho])] with Y h
  intro a M N Q ha hb hM hN hQ p _ F ξ f hf hi hg
  exact h ha hb hM hN hQ hf hi hg

theorem expand_one (hy : 1 ≤ Y) (hz : 2 ≤ Y^overhead) (h : inRange Y skew x)
    (hl : x ≤ y) (hu : y ≤ 2*x) : inRange Y (5*step) y := by
  have hp := zero_lt_one.trans_le hy
  have hx : Cover Y x (1+skew) := ⟨le_trans (by positivity) h.1,h.2⟩
  have hc : Cover Y 2 overhead := ⟨by norm_num,hz⟩
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hy
    (by norm_num [skew,step,base] : 1-5*step ≤ 1-skew)).trans (h.1.trans hl),
    hu.trans ((hc.mul hx hp).weaken hy (by norm_num [skew,step,overhead,base])).le⟩

theorem Wide.raw (H₀ : Wide Y M N Q) (hr : RawBound Y) (ha : a ≠ 0) (hb : |(a:ℝ)| ≤ Y^step)
    (U : ℝ) (hl : M ≤ U) (hu : U ≤ 2*M) :
    RawCriterion U N Q (M^(-Model.gain)) (Y^(2-11*step)) a := by
  have hm := H₀.mpos
  have hn := H₀.npos
  have hq := H₀.qpos
  have he : Y^(492800*step) ≤ M^Model.gain :=
    (Real.rpow_le_rpow_of_exponent_le H₀.hy (by
      norm_num [step,skew,base,Model.gain] : 492800*step ≤ (1-skew)*Model.gain)).trans
        (below_power H₀.m.1 (by norm_num [Model.gain]) H₀.xpos)
  have hc : M^(-Model.gain) ≤ Y^(-(492800*step)) := by
    have := H₀.xpos
    rw [Real.rpow_neg hm.le,Real.rpow_neg this.le]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr he
  intro p _ F G f hf hg hu₀
  exact hr ha hb (expand_one H₀.hy H₀.two H₀.m hl hu)
    (expand_one H₀.hy H₀.two H₀.n le_rfl (by linarith))
    (expand_one H₀.hy H₀.two H₀.q le_rfl (by linarith)) hf hg (hu₀.trans hc)

end Central

end
end
end Complements
