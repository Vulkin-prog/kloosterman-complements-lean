module

public import KloostermanComplements.SumVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rational expansion retaining the logarithmic Archimedean kernel -/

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

def packet (w₀ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T : ℝ) (s : RationalPoint) (w m : ℕ) :=
  outputWeight (𝓕 w₀) Ψ X T w m * modulation s.1 s.2 m

def residuePhase (s : RationalPoint) (w : ℕ) := conj (modulation s.1 s.2 w)

theorem residuePhase_norm (s : RationalPoint) (w : ℕ) : ‖residuePhase s w‖ = 1 := by
  rw [residuePhase,Complex.norm_conj]
  exact additive_norm _

theorem relative_phase (s : RationalPoint) (m w : ℕ) :
    additive (rationalPoint s * ((m:ℝ)-w)) =
    modulation s.1 s.2 m * residuePhase s w := by
  rw [residuePhase,modulation,modulation,Int.cast_natCast,rationalPoint,mul_sub,
    mul_comm _ (m:ℝ),mul_comm _ (w:ℝ)]
  exact FreeNumerator.phase_sub _ _

theorem output_arch (hw : WindowTest w₀) (ht : 0 < T) (Ψ : ℝ → ℂ)
    (X : ℝ) (w m : ℕ) :
    outputWeight (𝓕 w₀) Ψ X T w m =
      Ψ (m/X) * (1/w:ℂ) * Model.arch T w₀ (log m-log w) := by
  rw [outputWeight,direct,angle,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    sub_sub_cancel,hw.kernel ht,show -T * (log m - log w) = T * (log w - log m) by ring]
  push_cast
  ring

theorem additive_model (hw : WindowTest w₀) (ht : 0 < T) (Ψ : ℝ → ℂ)
    (E : Model.Series ι) (X : ℝ) (R m : ℕ) :
    Model.smooth E R X T w₀ Ψ m =
      ∑ i ∈ E.support, E.amount i * ∑ s ∈ fractions R,
        residuePhase s (E.place i) * packet w₀ Ψ X T s (E.place i) m := by
  simp only [Model.smooth,kernel_in_fractions,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
  rw [packet,relative_phase,output_arch hw ht]
  ring

theorem packet_test (b₁ : Parameters M T B C (𝓕 w₀) Ψ)
    (hw : w ∈ sourceBand M) (hJ : Segment U J) (hs : J ⊆ sourceBand M)
    (hL : 0 ≤ L)
    (hg : ∀ I, Segment U I → ‖∑ m ∈ I, modulation s.1 s.2 m * G m‖ ≤ L) :
    ‖∑ m ∈ J, packet w₀ Ψ M T s w m * G m‖ ≤ 41*(B*(T/M)*C)*L := by
  conv_lhs => simp only [packet,mul_assoc]
  exact abel hs hJ hL (output_variation b₁ hw) hg

end Central

end
end
end Complements
