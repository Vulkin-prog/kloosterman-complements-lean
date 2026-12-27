module

public import KloostermanComplements.WideCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithms and the frequency window for the projected estimate -/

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


def auxLength (Y : ℝ) := Y^(3/2:ℝ)

theorem power_four (h : Cover Y x 4) : x ≤ Y^4 := by
  simpa using h.le

theorem Columns.mono (h : Columns C) (hC : C ≤ Z) : Columns Z := by
  intro Y Q N a e t d _ F G hR hF hG hz
  have := zero_lt_one.trans_le hR.large
  exact (h hR hF hG hz).trans (mul_le_mul_of_nonneg_right hC (by positivity))

structure BaseCase (Y : ℝ) : Prop where
  hy : 1 ≤ Y
  logs : Logs (auxLength Y) (Y^overhead)
  cols : Columns (Y^overhead)
  div : ∀ i : ℕ, (i:ℝ) ≤ Y^4 → tau i ≤ Y^overhead
  raw : RawBound Y

theorem base_case : ∀ᶠ Y in atTop, BaseCase Y := by
  obtain ⟨C,_,hc⟩ := Columns.exists_bound
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop overhead_pos).eventually
    (eventually_ge_atTop ((2:ℝ)^20)), (tendsto_rpow_atTop overhead_pos).eventually
    (eventually_ge_atTop C), Sampling.overhead_small overhead_pos,
    Sampling.absorb 32 1 overhead_pos,raw_eventual] with Y hy hb hC ht hs hr
  have hp := zero_lt_one.trans_le hy
  have hx : 1 ≤ auxLength Y := Real.one_le_rpow hy (by norm_num)
  refine ⟨hy,⟨hx,hb,?_⟩,hc.mono hC,fun i hi => (Sampling.tau_le hi).trans ht,hr⟩
  have h₂ : Cover Y 2 overhead := ⟨by norm_num,le_trans (by norm_num) hb⟩
  have h₄ : 2*auxLength Y ≤ Y^4 :=
    power_four ((h₂.mul (same hp (3/2)) hp).weaken hy (by norm_num [overhead,base]))
  have hlog := Real.log_le_log (by linarith : 0 < 2*auxLength Y)
    (h₄.trans (le_max_right 1 _))
  have hl := Real.log_nonneg (le_max_left 1 (Y^4))
  rw [pow_one] at hs
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hs
  unfold Sampling.overhead
  exact le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)

variable (H₀ : Wide Y M N Q)
include H₀

theorem Wide.qsize : Q ≤ auxLength Y :=
  (H₀.qcover.weaken H₀.hy (by norm_num [skew,base])).le

theorem Wide.cutoff : top M ≤ 2*auxLength Y := by
  have h : top M ≤ auxLength Y := (H₀.tcover.weaken H₀.hy (by norm_num)).le
  linarith [H₀.qsize,H₀.qpos]

theorem Wide.frequency (ha : a ≠ 0) (hb : |(a:ℝ)| ≤ Y^step)
    (hd : (d:ℝ) ≤ top M) (he : e ∈ window (auxLength Y)) : ColumnRange Y Q N d (a*e) := by
  have hp := H₀.xpos
  obtain ⟨he,he'⟩ := mem_window.mp he
  refine ⟨H₀.hy,?_,?_,H₀.npos.le,?_,hd.trans
    (H₀.tcover.weaken H₀.hy (by norm_num)).le,mul_ne_zero ha he,?_⟩
  · have h := (Real.rpow_le_rpow_of_exponent_le H₀.hy
      (by norm_num [skew,base] : (1-1/1600:ℝ) ≤ 1-skew)).trans H₀.q.1
    rwa [Real.rpow_sub hp,Real.rpow_one] at h
  · rw [← Real.rpow_add_one hp.ne']
    exact (H₀.qcover.weaken H₀.hy (by norm_num [skew,base])).le
  · rw [← Real.rpow_add_one hp.ne']
    exact (H₀.ncover.weaken H₀.hy (by norm_num [skew,base])).le
  · rw [Int.cast_mul,abs_mul]
    have hc : Cover Y |(a:ℝ)| step := ⟨abs_nonneg _,hb⟩
    have hu : Cover Y |(e:ℝ)| (3/2) := ⟨abs_nonneg _,he'⟩
    exact ((hc.mul hu hp).weaken H₀.hy (by norm_num [step,base])).le

theorem Wide.room : top M*bottom M ≤ M ∧ top M*bottom M ≤ N := by
  have h : Cover Y (top M*bottom M) (1-skew) :=
    (H₀.tcover.mul H₀.bcover H₀.xpos).weaken H₀.hy (by norm_num [skew,base])
  exact ⟨h.le.trans H₀.m.1,h.le.trans H₀.n.1⟩

end Central

end
end
end Complements
