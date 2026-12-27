module

public import KloostermanComplements.RelativeBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corollary 11.2 with a relative error and explicit local precision -/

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

/-- Corollary 11.2 with a relative error, a growing residue and a single explicit
exponent for the input estimate. The factor supplying that estimate may vary. -/
theorem corollary_11_2_stronger (A : ℝ) (k B : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      a ≠ 0 → |(a:ℝ)| ≤ Y^step → inRange Y skew M → inRange Y skew N →
      inRange Y skew Q → Short M U V → Mild C k U u → Mild C k V v → Mild C k N G →
      OnOne U V N u v G B (required k B ⌈A⌉₊) C →
      ordinary a Q U V N u v G ≤ M*N/(log Y)^A := by
  filter_upwards [theorem_11_1_stronger hC k,base_case,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^20)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C*10^(required k B ⌈A⌉₊))),
    split_small k B ⌈A⌉₊,negative_cost ⌈A⌉₊]
    with Y hh hc hY hl h₁ h₂ h₃ h₄ a M N Q U V u v G ha hb hm hn hq hs hu hv hg h
  have H₀ : Wide Y M N Q := ⟨hc.hy,hc.logs.big,hm,hn,hq⟩
  have hR := H₀.ready hY hl hC h₁ hs hu hv hg
  have he := H₀.localize hs (le_trans (by norm_num) hl) hC h₂ h
  exact H₀.recover hR hl h₃ he (hh ha hb hm hn hq hs hu hv hg).2 h₄ (Nat.le_ceil A)

theorem corollary_11_2 (ha : a ≠ 0) (A : ℝ) (k B : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      Centered C Y M → Centered C Y N → Centered C Y Q → M*N ≤ C*Y^2 →
      Short M U V → Mild C k U u → Mild C k V v → Mild C k N G →
      OnOne U V N u v G B (required k B ⌈A⌉₊) C →
      ordinary a Q U V N u v G ≤ C*Y^2/(log Y)^A := by
  filter_upwards [corollary_11_2_stronger A k B hC,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop step_pos).eventually (eventually_ge_atTop |(a:ℝ)|),
    (tendsto_rpow_atTop overhead_pos).eventually (eventually_ge_atTop C)]
    with Y hh hy hb hc M N Q U V u v G hm hn hq hvol hs hu hv hg h
  exact (hh ha hb (hm.widen hC hy hc) (hn.widen hC hy hc)
    (hq.widen hC hy hc) hs hu hv hg h).trans
      (div_le_div_of_nonneg_right hvol (Real.rpow_nonneg (Real.log_nonneg hy) _))

end Central

end
end
end Complements
