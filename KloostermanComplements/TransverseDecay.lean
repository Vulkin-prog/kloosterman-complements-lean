module

public import KloostermanComplements.MajorEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A summable majorant for the change in the output coordinate alone -/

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
variable (b₁ : Parameters X T B C g₀ Ψ)
include b₁

theorem adjacent_guard (hy : X ≤ y) (hy' : y ≤ 4*X) (hl : X ≤ y-↑(h+1:ℤ))
    (hr : y-↑(h+1:ℤ) ≤ 4*X) :
    ∃ r : ℤ, (r = h ∨ r = h+1) ∧ Guard (h:ℝ) (FourierModel.radius X T r) (angle T y h) ∧
      Guard (h:ℝ) (FourierModel.radius X T r) (angle T y (h+1)) := by
  have hx := b₁.large
  have ht := b₁.rpos
  have he : y-↑(h+1:ℤ) = y-h-1 := by push_cast;ring
  have ha := b₁.angle_guard (h := h) hy (by linarith) (by linarith) (by linarith)
  have hb := b₁.angle_guard (h := h+1) hy (by linarith) (by linarith) (by linarith)
  by_cases hn : 0 ≤ h
  · have hh : 0 ≤ (h:ℝ) := by exact_mod_cast hn
    have hh' : 0 ≤ ((h+1:ℤ):ℝ) := by positivity
    refine ⟨h,Or.inl rfl,ha,?_⟩
    rw [Guard,ite_eq_left hh]
    rw [Guard,ite_eq_left hh'] at hb
    exact (show FourierModel.radius X T h ≤ FourierModel.radius X T (h+1) by
      rw [FourierModel.radius,FourierModel.radius,abs_of_nonneg hh,abs_of_nonneg hh',Int.cast_add,Int.cast_one]
      gcongr; linarith).trans hb
  have hh : (h:ℝ) < 0 := by exact_mod_cast not_le.mp hn
  have hh' : ((h+1:ℤ):ℝ) ≤ 0 := by exact_mod_cast (show h+1 ≤ 0 by omega)
  refine ⟨h+1,Or.inr rfl,?_,?_⟩
  · rw [Guard,ite_eq_right hh.not_ge]
    rw [Guard,ite_eq_right hh.not_ge] at ha
    exact (show FourierModel.radius X T (h+1) ≤ FourierModel.radius X T h by
      rw [FourierModel.radius,FourierModel.radius,abs_of_nonpos hh',abs_of_neg hh,Int.cast_add,Int.cast_one]
      gcongr; linarith).trans ha
  rw [Guard,ite_eq_right hh.not_ge]
  rcases hh'.eq_or_lt with h₀|h₀
  · simp only [angle,FourierModel.radius,h₀,abs_zero,mul_zero,sub_zero,sub_self,neg_zero,le_refl]
  rwa [Guard,ite_eq_right h₀.not_ge] at hb

theorem transverse_shift (hl : X ≤ y-↑(h+1:ℤ)) :
    |angle T y h - angle T y (h+1)| ≤ 4*T/X := by
  have hx := b₁.xpos
  have ht := b₁.tpos
  have he : y-↑(h+1:ℤ)-(y-h) = -1 := by push_cast;ring
  rw [angle,angle,← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (log_abs (show 0 < X/4 by positivity)
    (by linarith) (by linarith)) ht.le).trans_eq ?_
  rw [he,abs_neg,abs_one]
  ring

theorem transverse_decay (hy : X ≤ y) (hy' : y ≤ 4*X) (hl : X ≤ y-↑(h+1:ℤ))
    (hr : y-↑(h+1:ℤ) ≤ 4*X) :
    ‖direct g₀ Ψ X T y h - direct g₀ Ψ X T y (h+1)‖ ≤
      (5*B*T/X)*C * (meshWeight (T/X) h + meshWeight (T/X) (h+1)) := by
  obtain ⟨r,h₀,ha,hb⟩ := adjacent_guard b₁ hy hy' hl hr
  have ht := b₁.tpos
  have hx := b₁.xpos
  have hc := b₁.cpos
  have hB := b₁.bpos
  have hu := b₁.radius_nn r
  have hg := (b₁.decay.change hu ha hb).trans
    (mul_le_mul_of_nonneg_left (transverse_shift b₁ hl) (by positivity))
  have he := b₁.psi_step (y-↑(h+1:ℤ))
  rw [show y-↑(h+1:ℤ)+1 = y-h by push_cast;ring] at he
  have hz : ‖((T/y:ℝ):ℂ)-((T/y:ℝ):ℂ)‖ ≤ 0 := by simp
  have hm : meshWeight (T/X) r ≤ meshWeight (T/X) h + meshWeight (T/X) (h+1) := by
    rcases h₀ with rfl|rfl
    · exact le_add_of_nonneg_right (b₁.mesh _)
    · exact le_add_of_nonneg_left (b₁.mesh _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  apply b₁.absorb0 (by positivity)
  refine (three_terms (b₁.cutoff.bounded _) (b₁.prefactor hy) (b₁.prefactor hy)
    (b₁.decay.bound _ _ hu ha.abs) he hz hg).trans ?_
  simp only [mul_zero,zero_mul,add_zero]
  have hl := b₁.lower
  field_simp
  linarith

end Central

end
end
end Complements
