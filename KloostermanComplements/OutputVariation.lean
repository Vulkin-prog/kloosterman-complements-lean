module

public import KloostermanComplements.TransverseDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total variation of the Archimedean weight on an arbitrary subset of the central band -/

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

def outputWeight (g₀ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T : ℝ) (y m : ℕ) :=
  direct g₀ Ψ X T y ((y:ℤ)-m)

def costVariation (J : Finset ℕ) (F : ℕ → ℂ) (L : ℝ) : Prop :=
  (∀ i : ℕ, ‖F i‖ ≤ L) ∧ (∑ i ∈ J, ‖F (i+1)-F i‖) ≤ 40*L

theorem finite_mesh (ht : 0 < T) (hu : T ≤ 1) (J : Finset ℕ) (k : ℤ) :
    ∑ i ∈ J, meshWeight T (k-i) ≤ 4 := by
  let s := J.image (fun i : ℕ => k - i)
  have he : (∑ i ∈ J, meshWeight T (k-i)) = ∑ h ∈ s, meshWeight T h := by
    unfold s
    rw [sum_image]
    intro a _ b _ h
    dsimp at h
    omega
  rw [he]
  refine (sum_le_sum fun h _ => mesh_le ht hu h).trans ?_
  rw [← mul_sum]
  have hs := (majorant_sum ht).summable.sum_le_tsum s (fun h _ => majorant_nn ht h)
  rw [(majorant_sum ht).tsum_eq] at hs
  linarith

variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem output_weight (hw : w ∈ sourceBand X) (m : ℕ) :
    ‖outputWeight g₀ Ψ X T w m‖ ≤ B*(T/X)*C := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  obtain ⟨hl,hu⟩ := (mem_sourceBand hx.le).mp hw
  rw [outputWeight,direct,norm_mul,norm_mul,mul_assoc]
  exact mul_le_mul (b₁.cutoff.bounded _) (mul_le_mul (b₁.prefactor hl.le)
    (b₁.decay.uniform _) (norm_nonneg _) (by positivity)) (by positivity) hb.le

theorem output_step (hw : w ∈ sourceBand X) (hm : m ∈ sourceBand X) :
    ‖outputWeight g₀ Ψ X T w (m+1)-outputWeight g₀ Ψ X T w m‖ ≤
      (5*B*T/X)*C * (meshWeight (T/X) ((w:ℤ)-1-m) + meshWeight (T/X) ((w:ℤ)-m)) := by
  obtain ⟨hy,hy'⟩ := (mem_sourceBand b₁.xpos.le).mp hw
  obtain ⟨hm,hm'⟩ := (mem_sourceBand b₁.xpos.le).mp hm
  have he : (w:ℝ)-↑((w:ℤ)-1-m+1) = m := by push_cast;ring
  have h := transverse_decay b₁ hy.le hy' (he.symm ▸ hm.le) (he.symm ▸ hm')
    (h := (w:ℤ)-1-m)
  rw [show (w:ℤ)-1-m+1 = w-m by ring] at h
  rw [outputWeight,outputWeight,show (w:ℤ)-↑(m+1:ℕ) = w-1-m by omega]
  exact h

theorem output_variation (hw : w ∈ sourceBand X) :
    costVariation (sourceBand X) (outputWeight g₀ Ψ X T w) (B*(T/X)*C) := by
  refine ⟨output_weight b₁ hw,?_⟩
  refine (sum_le_sum fun _ hi => output_step b₁ hw hi).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have := b₁.bpos
  have := b₁.cpos
  have := b₁.tpos
  have := b₁.xpos
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (finite_mesh b₁.rpos b₁.rsmall _ _) (finite_mesh b₁.rpos b₁.rsmall _ _))
    (by positivity)).trans_eq (by ring)

end Central

end
end
end Complements
