module

public import KloostermanComplements.WidePreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A power saving in the periodic model with three independent scales -/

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
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {y u₀ v₀ : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {Ψ : ℝ → ℂ}
variable {P : ℕ} {M₀ : ℝ} {f₀ : ZMod P → ℂ}


def Short (M U V : ℝ) : Prop :=
  U*V = M ∧ M^(1/5:ℝ) ≤ U ∧ M^(1/5:ℝ) ≤ V

theorem Short.large (hs : Short M U V) (hm : 1 ≤ M) :
    1 ≤ U ∧ 1 ≤ V ∧ U ≤ M ∧ V ≤ M := by
  obtain ⟨h,hl,hr⟩ := hs
  have hc : 1 ≤ M^(1/5:ℝ) := Real.one_le_rpow hm (by norm_num)
  have hu := hc.trans hl
  have hv := hc.trans hr
  exact ⟨hu,hv,h ▸ (le_mul_of_one_le_right (zero_le_one.trans hu) hv),
    h ▸ (le_mul_of_one_le_left (zero_le_one.trans hv) hu)⟩

def Point (U A : ℝ) (u : ℕ → ℂ) : Prop := ∀ i ∈ box U, ‖u i‖ ≤ A

theorem Point.mono (h : Point U A u) (ha : A ≤ B) : Point U B u :=
  fun i hi => (h i hi).trans ha

def BoxBound (Y : ℝ) : Prop :=
  ∀ {a : ℤ} {M N Q U V : ℝ} {u v G : ℕ → ℂ}, a ≠ 0 → |(a:ℝ)| ≤ Y^step →
    inRange Y skew M → inRange Y skew N → inRange Y skew Q →
    Short M U V → Point U (Y^inputRate) u → Point V (Y^inputRate) v →
    Point N (Y^inputRate) G → triple a (bottom M) Q U V N u v G ≤ Y^(2-saving)

/-- The independent range does not require the product to be comparable to Y². -/
theorem independent : ∀ᶠ Y in atTop, BoxBound Y := by
  obtain ⟨B,hb⟩ := windows.cutoff
  let g := windows.compact.toSchwartzMap windows.smooth
  obtain ⟨C,hc⟩ := decay_exists (𝓕 g)
  obtain ⟨M₀,h₀⟩ := eventually_atTop.1
    (approximation windows accuracy_pos (by norm_num [accuracy,overhead,base,Model.tiny]) le_rfl)
  have ht := tendsto_rpow_atTop overhead_pos
  filter_upwards [base_case,ht.eventually (eventually_ge_atTop B),
    ht.eventually (eventually_ge_atTop C),ht.eventually (eventually_ge_atTop M₀)] with Y h hB hC hM
  intro a M N Q U V u v G ha ha' hm hn hq hs hu hv hg
  have H₀ : Wide Y M N Q := ⟨h.hy,h.logs.big,hm,hn,hq⟩
  have hP := H₀.prepared h ha ha'
  obtain ⟨hU,hV,_,_⟩ := hs.large H₀.mone
  obtain ⟨p,hp,hl,hr⟩ := cycle_exists H₀.mone
  have : Fact p.Prime := ⟨hp⟩
  have hc₀ : Y^inputRate ≤ Y^overhead := Real.rpow_le_rpow_of_exponent_le h.hy
    (by norm_num [inputRate,overhead,base])
  have hd := standard_parameters H₀.mfour hb windows.plateau hc
  have ht₀ := h₀ M (hM.trans H₀.at_scale) hl.le hr hs.1 hs.2.1 hs.2.2
    (liftSeq_bound (zero_le_one.trans hU) (hu.mono H₀.input))
    (liftSeq_bound (zero_le_one.trans hV) (hv.mono H₀.input))
  exact (hP.finite hU hV hs.1 hl.le hr (hu.mono hc₀) (hv.mono hc₀)
    (hg.mono hc₀) hd windows.window hB hC ht₀).trans H₀.total

end Central

end
end
end Complements
