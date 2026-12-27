module

public import KloostermanComplements.CentralBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite reduction of the three-factor discrepancy to a single price -/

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

variable (H₀ : Prepared a Y X M N Q Z ε L)
include H₀

theorem Prepared.dyad [Fact P.Prime] (h₁ : M ≤ M₀) (h₂ : M₀ ≤ 2*M) (hU : 1 ≤ U) (hV : 1 ≤ V) (huv : U*V = M)
    (hl : 4000*M ≤ P) (hr : (P:ℝ) ≤ 8000*M)
    (hu : ∀ i ∈ box U, ‖u i‖ ≤ Z) (hv : ∀ j ∈ box V, ‖v j‖ ≤ Z)
    (hg : ∀ n ∈ box N, ‖G n‖ ≤ Z)
    (b₁ : Parameters M (Model.height M) B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hb : B ≤ Z) (hc : C ≤ Z)
    (hs : Estimates P M U V ε (liftSeq u) (liftSeq v) w₀ Ψ) :
    discrepancy a (bottom M) Q (box N) (box M₀) (productSeq U V u v) G ≤
      uniformCost M N Z ε L + (smoothCost Y M N Q Z + bandCost M N Z) := by
  have hm := H₀.mpos
  have hup := zero_lt_one.trans_le hU
  have hvp := zero_lt_one.trans_le hV
  have hp : 4*M < P := by linarith
  have he : Source (productSeries U V u v) M (4*Z^2) := by
    rw [← huv]
    exact input_source hU hV H₀.zpos.le (liftSeq_bound hup.le hu) (liftSeq_bound hvp.le hv)
  have he' := H₀.residual hup hvp huv hl hr hu hv hs
  refine (discrepancy_add fun m h => cycle_agreement hup hvp huv hp u v w₀ Ψ
    (dyad_band hm.le h₁ h₂ h)).trans ?_
  exact add_le_add (H₀.uniform h₁ h₂ hl hr he' hs.cubic hs.circle hg)
    (H₀.smooth h₁ h₂ b₁ hw hb hc he hs.point hg)

theorem Prepared.finite [Fact P.Prime] (hU : 1 ≤ U) (hV : 1 ≤ V) (huv : U*V = M)
    (hl : 4000*M ≤ P) (hr : (P:ℝ) ≤ 8000*M)
    (hu : ∀ i ∈ box U, ‖u i‖ ≤ Z) (hv : ∀ j ∈ box V, ‖v j‖ ≤ Z)
    (hg : ∀ n ∈ box N, ‖G n‖ ≤ Z)
    (b₁ : Parameters M (Model.height M) B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hb : B ≤ Z) (hc : C ≤ Z)
    (hs : Estimates P M U V ε (liftSeq u) (liftSeq v) w₀ Ψ) :
    triple a (bottom M) Q U V N u v G ≤ bill Y M N Q Z ε L := by
  have hm := H₀.mpos
  rw [triple_eq (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV) huv,bill,two_mul]
  have h₀ : M ≤ 2*M := by linarith
  exact (discrepancy_bands ..).trans (add_le_add
    (H₀.dyad le_rfl h₀ hU hV huv hl hr hu hv hg b₁ hw hb hc hs)
    (H₀.dyad h₀ le_rfl hU hV huv hl hr hu hv hg b₁ hw hb hc hs))

end Central

end
end
end Complements
