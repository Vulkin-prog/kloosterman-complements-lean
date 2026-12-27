module

public import KloostermanComplements.PowerInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balanced bound for growing right-hand sides and variable exponents -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Filter

variable {ν δ Y M : ℝ} {a : ℤ}

def inRange (Y ν M : ℝ) := Y^(1-ν) ≤ M ∧ M ≤ Y^(1+ν)

theorem inRange.balanced (hy : 1 ≤ Y) (hν : ν ≤ 5*δ) (h : inRange Y ν M) :
    balanced Y (Y^δ) M := by
  have hp := zero_lt_one.trans_le hy
  rw [Amplification.balanced,← Real.rpow_mul_natCast hp.le,
    show δ*((5:ℕ):ℝ) = 5*δ by norm_num;ring]
  have hl := (Real.rpow_le_rpow_of_exponent_le hy hν)
  obtain ⟨hl',hu⟩ := h
  rw [Real.rpow_sub hp,Real.rpow_one] at hl'
  rw [Real.rpow_add hp,Real.rpow_one] at hu
  exact ⟨(div_le_div_of_nonneg_left hp.le (by positivity) hl).trans hl',
    hu.trans (mul_le_mul_of_nonneg_left hl hp.le)⟩

def cutWeight (M : ℝ) (F : ℤ → ℂ) := fun z => if z ∈ dyad M then F z else 0

theorem cut_unit {F : ℤ → ℂ} (h : ∀ i ∈ dyad M, ‖F i‖ ≤ 1) :
    ∀ z, ‖cutWeight M F z‖ ≤ 1 := by
  intro z
  rw [cutWeight]
  split
  · exact h z ‹_›
  · simp

theorem cut_raw (M N Q : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) :
    raw M N Q a (cutWeight M F) (cutWeight N ξ) = raw M N Q a F ξ := by
  refine sum_congr rfl fun q _ => congrArg norm (sum_congr rfl fun n hn =>
    sum_congr rfl fun m hm => ?_)
  simp only [cutWeight,ite_eq_left hn,ite_eq_left (mem_filter.mp hm).1]

def PowerBound (δ : ℝ) :=
  ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q : ℝ} {P : ℕ} [Fact P.Prime]
    {F ξ : ℤ → ℂ} {f : ZMod P → ℂ},
    a ≠ 0 → |(a:ℝ)| ≤ Y^δ →
    inRange Y (5*δ) M → inRange Y (5*δ) N → inRange Y (5*δ) Q →
    Model M F f → (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
    gowersNorm 3 f ≤ Y^(-(492800*δ)) → raw M N Q a F ξ ≤ Y^(2-11*δ)

theorem power_bound (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16) :
    PowerBound δ := by
  filter_upwards [eventual_scale hd,eventual_columns hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop ((2:ℝ)^30))]
    with Y hs hc hx a M N Q P _ F ξ f ha hb hM hN hQ hf hi hg
  have hy := hs.xone
  have hp := hs.xpos
  let w : Setting := ⟨a,Y,Y^δ,M,N,Q,ha,hb,hx,room_delta hy hu,hs,
    hM.balanced hy le_rfl,hN.balanced hy le_rfl,hQ.balanced hy le_rfl⟩
  have ht : Model w.M (cutWeight M F) f :=
    ⟨hf.lower,hf.upper,hf.unit,fun i hi => by rw [cutWeight,ite_eq_left hi];exact hf.agree i hi⟩
  have hF : ∀ i ∈ dyad M, ‖F i‖ ≤ 1 := fun i hj => by rw [← hf.agree i hj];exact hf.unit _
  have he := finite_raw w ht (cut_unit hF) (cut_unit hi) (scales_delta w hd hu rfl)
    (field_delta w (δ := δ) rfl hg) (hc w rfl rfl)
  change raw M N Q a (cutWeight M F) (cutWeight N ξ) ≤ Y^2/(Y^δ)^11 at he
  rw [cut_raw,← Real.rpow_mul_natCast hp.le,
    show δ*((11:ℕ):ℝ) = 11*δ by norm_num;ring] at he
  rwa [Real.rpow_sub hp,Real.rpow_two]

end Amplification

end
end
end Complements
