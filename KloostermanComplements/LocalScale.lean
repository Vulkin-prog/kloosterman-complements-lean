module

public import KloostermanComplements.LogSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Converting the local logarithms on all three factors -/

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

open FreeNumerator.Conduct (twistI chare chare_nn fixed_band in_window)
open DirichletCharacter
variable {s : Finset ℕ} {χ : DC q} {ψ : DC d}
    {E L₀ D₁ R₁ x y t : ℝ} {K₀ B₀ A₀ v₀ j₀ : ℕ}

/-- The factor obeying the hypothesis uses its own length in the logarithm. -/
def OnOne (U V N : ℝ) (u v G : ℕ → ℂ) (B j : ℕ) (C : ℝ) :=
  Bias U B (C/(log U)^j) u ∨ Bias V B (C/(log V)^j) v ∨ Bias N B (C/(log N)^j) G

theorem scale_ratio (hp : 0 < Y) (hl : 1 ≤ log Y) (hu : Y^(1/10:ℝ) ≤ U)
    (hc : 1 ≤ C) (h : C*10^(required k B₀ A₀) ≤ log Y) :
    C/(log U)^(required k B₀ A₀) ≤ errorRate Y k B₀ A₀ := by
  have hh := Real.log_le_log (by positivity) hu
  rw [Real.log_rpow hp] at hh
  have ht : 0 < log U := by linarith
  have hL : 0 < log Y := by linarith
  have hp₀ : 0 < C := zero_lt_one.trans_le hc
  have hu₀ : 0 < splitAt Y k B₀ A₀ := by unfold splitAt logScale; positivity
  have he : 10^(required k B₀ A₀) * (log U)^(required k B₀ A₀) ≥
      (log Y)^(required k B₀ A₀) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hL.le (by linarith) _
  rw [errorRate,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (10:ℝ)^(required k B₀ A₀))
  rw [← mul_assoc,mul_comm _ C]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_trans ?_ he)
  rw [required,splitAt,logScale,← pow_mul,← pow_mul,
    show 2*(splitDegree k B₀ A₀*4) = 8*splitDegree k B₀ A₀ by omega,pow_succ']

theorem Wide.lower (H₀ : Wide Y M N Q) (hs : Short M U V) :
    Y^(1/10:ℝ) ≤ U ∧ Y^(1/10:ℝ) ≤ V ∧ Y^(1/10:ℝ) ≤ N := by
  have h : Y^(1/10:ℝ) ≤ M^(1/5:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le H₀.hy
      (by norm_num [skew,base] : (1/10:ℝ) ≤ (1-skew)*(1/5))).trans
        (below_power H₀.m.1 (by norm_num) H₀.xpos)
  exact ⟨h.trans hs.2.1,h.trans hs.2.2,(Real.rpow_le_rpow_of_exponent_le H₀.hy
    (by norm_num [skew,base] : (1/10:ℝ) ≤ 1-skew)).trans H₀.n.1⟩

theorem Wide.localize (H₀ : Wide Y M N Q) (hs : Short M U V) (hl : 1 ≤ log Y)
    (hc : 1 ≤ C) (hh : C*10^(required k B₀ A₀) ≤ log Y)
    (h : OnOne U V N u v G B₀ (required k B₀ A₀) C) :
    OneBias U V N u v G B₀ (errorRate Y k B₀ A₀) := by
  obtain ⟨hu,hv,hn⟩ := H₀.lower hs
  have hp := H₀.xpos
  have he : 0 ≤ Y^(1/10:ℝ) := by positivity
  rcases h with h|h|h
  · exact .inl (h.mono (he.trans hu) (scale_ratio hp hl hu hc hh))
  · exact .inr (.inl (h.mono (he.trans hv) (scale_ratio hp hl hv hc hh)))
  · exact .inr (.inr (h.mono (he.trans hn) (scale_ratio hp hl hn hc hh)))

end Central

end
end
end Complements
