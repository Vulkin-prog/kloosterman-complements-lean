module

public import KloostermanComplements.RestoreAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A concrete logarithmic split and its two equal costs -/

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

def logScale (Y : ℝ) : ℝ := (log Y)^2
def splitDegree (k b a : ℕ) := leakage k b + (a+1)
def required (k b a : ℕ) := 8*splitDegree k b a + 1
def splitAt (Y : ℝ) (k b a : ℕ) := (logScale Y)^(splitDegree k b a)
def errorRate (Y : ℝ) (k b a : ℕ) := 1/(splitAt Y k b a)^4

theorem log_box (h : 2 ≤ Y) (hl : 2^20 ≤ log Y) : LogBox (Y^4) (logScale Y) := by
  have hp : 1 ≤ Y := by linarith
  have hx : Y ≤ Y^4 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 4)
  have he : 1 ≤ log Y := le_trans (by norm_num) hl
  have hh : log Y ≤ logScale Y := le_self_pow₀ he (by decide : (2:ℕ) ≠ 0)
  have hlog : 1 ≤ log (Y^4) := he.trans (Real.log_le_log (by linarith) hx)
  refine ⟨⟨hp.trans hx,hl.trans hh,?_⟩,h.trans hx,hlog⟩
  have hY := zero_lt_one.trans_le hp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,logScale]
  push_cast
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (200:ℝ) ≤ 2^20) hl))
    (log_nonneg hp)]

theorem log_scale_ge (hl : 2^20 ≤ log Y) : 2^20 ≤ logScale Y :=
  hl.trans (le_self_pow₀ (le_trans (by norm_num) hl) (by decide : (2:ℕ) ≠ 0))

theorem split_ge (hl : 2^20 ≤ log Y) (k b a : ℕ) : 1 ≤ splitAt Y k b a :=
  one_le_pow₀ (le_trans (by norm_num) (log_scale_ge hl))

theorem split_small (k b a : ℕ) :
    ∀ᶠ Y in atTop, splitAt Y k b a ≤ Y^overhead := by
  simpa only [splitAt,logScale,← pow_mul,Real.rpow_natCast] using
    Sampling.Reduction.log_below (((2*splitDegree k b a:ℕ)):ℝ) overhead_pos

theorem split_cost (hl : 2^20 ≤ log Y) (k b a : ℕ) :
    (logScale Y)^(leakage k b) / splitAt Y k b a = 1/(logScale Y)^(a+1) := by
  have hp : 0 < logScale Y := lt_of_lt_of_le (by norm_num) (log_scale_ge hl)
  rw [splitAt,splitDegree,pow_add]
  field_simp

theorem split_low (hl : 2^20 ≤ log Y) (k b a : ℕ) :
    (logScale Y)^(leakage k b) * (splitAt Y k b a)^3 * errorRate Y k b a =
      1/(logScale Y)^(a+1) := by
  have hp := zero_lt_one.trans_le (split_ge hl k b a)
  rw [← split_cost hl k b a,errorRate]
  field_simp

theorem negative_cost (a : ℕ) :
    ∀ᶠ Y : ℝ in atTop, Y^(-base) ≤ 1/(logScale Y)^(a+1) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Sampling.Reduction.negative_power (((2*(a+1):ℕ)):ℝ) base_pos] with Y hy hh
  rwa [Real.rpow_neg (Real.log_nonneg hy),Real.rpow_natCast,pow_mul,← one_div] at hh

end Central

end
end
end Complements
