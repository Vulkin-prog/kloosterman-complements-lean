module

public import KloostermanComplements.TransverseStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One transverse difference controls all the distant fractions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

variable {P₀ : ℝ → ℂ}

def arcRadius (R : ℕ) := 1/(4*(R:ℝ)^2)

theorem chord (hθ : ¬Near θ (arcRadius R)) :
    1/(R:ℝ)^2 ≤ ‖additive θ - 1‖ := by
  have he : 4*distZ θ ≤ ‖additive θ - 1‖ := FreeNumerator.chord θ
  have hr := lt_of_not_ge (mt near_iff.mpr hθ)
  rw [arcRadius] at hr
  exact le_trans (by linarith [show 4*(1/(4*(R:ℝ)^2)) = 1/(R:ℝ)^2 by ring]) he

theorem signal_difference (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T y θ : ℝ) (h : ℤ) :
    signal g Ψ X T y θ h * additive θ - signal g Ψ X T y θ (h+1) =
    (direct g Ψ X T y h - direct g Ψ X T y (h+1))*additive (θ*(h+1)) := by
  rw [signal,signal,mul_assoc,← additive_add,Int.cast_add,Int.cast_one,
    show θ*(h+1) = θ*h+θ by ring,sub_mul]

theorem shift_tsum {F : ℤ → ℂ} (hs : Summable F) (z : ℂ) :
    (∑' h, F h) * (z-1) = ∑' h, (F h*z-F (h+1)) := by
  have he := hs.comp_injective (Equiv.addRight (1:ℤ)).injective
  change Summable (fun h => F (h+1)) at he
  rw [(hs.mul_right z).tsum_sub he,tsum_mul_right,
    show ∑' h, F (h+1) = ∑' h, F h from (Equiv.addRight (1:ℤ)).tsum_eq F,mul_sub,mul_one]

variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem Parameters.transverse_sum (hy : X ≤ y) (hy' : y ≤ 4*X) (θ : ℝ) :
    ‖∑' h, signal g₀ Ψ X T y θ h‖ * ‖additive θ - 1‖ ≤ 90*B*C*T^2/X := by
  have hx := b₁.xpos
  have hb := b₁.bpos
  have hc := b₁.cpos
  rw [← norm_mul,shift_tsum (b₁.signal_sum hy (by linarith) θ).1]
  simp_rw [signal_difference]
  rw [tsum_eq_sum (s := Plane.axis (6*X))]
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Plane.axis (6*X), 5*B*C*T^2/X^2 := by
        exact sum_le_sum fun h _ => by
          rw [norm_mul,additive_norm,mul_one]
          exact b₁.transverse hy hy' h
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right
          (axis_size (show 1 ≤ 6*X by linarith [b₁.large])) (by positivity)).trans_eq
            (by field_simp;ring)
  intro h hh
  obtain ⟨hl,hr⟩ := b₁.outside hy hy' hh
  rw [hl,hr,sub_self,zero_mul]

theorem Parameters.distant (hr : 0 < R) (hθ : ¬Near θ (arcRadius R))
    (hi : i ∈ sourceBand X) :
    ‖response g₀ Ψ X T θ i‖ ≤ 90*B*C*T^2/X * (R:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := (mem_sourceBand b₁.xpos.le).mp hi
  rw [← div_le_iff₀ (by positivity),div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (chord hθ) (norm_nonneg _)).trans
    (b₁.transverse_sum hl.le hu θ)

end FourierModel

end
end
end Complements
