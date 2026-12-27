module

public import KloostermanComplements.AdditiveModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common-interval criterion for the structured convolution -/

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
variable {E : Model.Series ι} {s : RationalPoint}

theorem atom_test (b₁ : Parameters M T B C (𝓕 w₀) Ψ)
    (hw : w ∈ sourceBand M) (hJ : Segment U J) (hs : J ⊆ sourceBand M)
    (hL : 0 ≤ L) (hg : ∀ s ∈ fractions R, ∀ I, Segment U I →
      ‖∑ m ∈ I, modulation s.1 s.2 m * G m‖ ≤ L) :
    ‖∑ m ∈ J, (∑ s ∈ fractions R, residuePhase s w * packet w₀ Ψ M T s w m) * G m‖ ≤
      (R:ℝ)^2 * (41*(B*(T/M)*C)*L) := by
  have := b₁.xpos
  have := b₁.tpos
  have := b₁.bpos
  have := b₁.cpos
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ fractions R, (41*(B*(T/M)*C)*L) := by
      refine norm_sum_le_of_le _ fun s hh => ?_
      simp only [mul_assoc,← mul_sum,norm_mul,residuePhase_norm,one_mul]
      simpa only [mul_assoc] using packet_test b₁ hw hJ hs hL (hg s hh)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (fractions_size _) (by positivity)

theorem model_test (b₁ : Parameters M T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (he : Source E M K) (hJ : Segment U J) (hs : J ⊆ sourceBand M)
    (hL : 0 ≤ L) (hg : ∀ s ∈ fractions R, ∀ I, Segment U I →
      ‖∑ m ∈ I, modulation s.1 s.2 m * G m‖ ≤ L) :
    ‖∑ m ∈ J, Model.smooth E R M T w₀ Ψ m * G m‖ ≤
      41*B*C*K*(R:ℝ)^2*T*L := by
  have hx := b₁.xpos
  have := b₁.tpos
  have := b₁.bpos
  have := b₁.cpos
  simp_rw [additive_model hw b₁.tpos]
  rw [show 41*B*C*K*(R:ℝ)^2*T*L = (K*M)*((R:ℝ)^2*(41*(B*(T/M)*C)*L)) by
    field_simp]
  simp only [sum_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he.total (by positivity))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  simp only [mul_assoc,← mul_sum,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have ht := atom_test b₁ (he.supported _ hi) hJ hs hL hg
  simpa only [sum_mul,mul_assoc] using ht

theorem Range.smooth (hp : Range Y X Z Q N W a) (hc : Columns D) (hD : 0 < D)
    (b₁ : Parameters M T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (he : Source E M K) (hr : (R:ℝ) ≤ W) (hJ : Segment U J) (hs : J ⊆ sourceBand M)
    (hA : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) :
    discrepancy a W Q (box N) J (Model.smooth E R M T w₀ Ψ) G ≤
      41*B*C*K*(R:ℝ)^2*T*price Y Q N Z W A D := by
  obtain ⟨V,h,hV⟩ := action_dual a W Q (box N) J (Model.smooth E R M T w₀ Ψ) G
  have := hp.logs.pos
  have := hp.qpos
  have := hp.npos
  have := hp.wpos
  have := hp.powers
  rw [h]
  refine model_test b₁ hw he hJ hs (by unfold price firstPrice secondPrice; positivity) ?_
  intro s hm I hI
  obtain ⟨hd,hb⟩ := mem_Icc.mp (mem_fractions.mp hm).1
  exact (hV ..).trans (hp.rational_phase hc hD hd ((Nat.cast_le.mpr hb).trans hr)
    hA hg hI s.2)

end Central

end
end
end Complements
