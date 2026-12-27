module

public import KloostermanComplements.SummableMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourth-order decay suffices for both the function and its first derivative -/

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

structure Decay (g : 𝓢(ℝ, ℂ)) (C : ℝ) : Prop where
  positive : 1 ≤ C
  bound : ∀ t u : ℝ, 0 ≤ u → u ≤ 6* |t| → ‖g t‖ ≤ C/(1+u)^4
  gradient : ∀ t u : ℝ, 0 ≤ u → u ≤ 6* |t| → ‖deriv g t‖ ≤ C/(1+u)^4

def seminormBound (g : 𝓢(ℝ, ℂ)) : ℝ :=
  2^4 * (Finset.Iic (4,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g

theorem seminorm_le (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (1+|t|)^4 * ‖g t‖ ≤ seminormBound g := by
  simpa only [seminormBound,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    using! SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
      (le_refl 4) (le_refl 0) g t

theorem rescale_fourth (g : 𝓢(ℝ, ℂ)) (hc : 6^4*seminormBound g ≤ C)
    (hu : 0 ≤ u) (ht : u ≤ 6* |t|) :
    ‖g t‖ ≤ C/(1+u)^4 := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  calc
    _ ≤ (6*(1+|t|))^4 * ‖g t‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4)
        (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (seminorm_le g t) (by positivity)).trans hc

theorem decay_exists (g : 𝓢(ℝ, ℂ)) : ∃ C, Decay g C := by
  let g' := SchwartzMap.derivCLM ℝ ℂ g
  let C := max 1 (max (6^4*seminormBound g) (6^4*seminormBound g'))
  refine ⟨C,le_max_left ..,fun _ _ => rescale_fourth g
    ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro t u hu ht
  rw [← SchwartzMap.derivCLM_apply ℝ]
  exact rescale_fourth g' ((le_max_right ..).trans (le_max_right ..)) hu ht

def Guard (s u z : ℝ) : Prop := if 0 ≤ s then u ≤ 6*z else u ≤ -(6*z)

theorem Guard.abs {s z : ℝ} (h : Guard s u z) : u ≤ 6* |z| := by
  unfold Guard at h
  split_ifs at h
  · linarith [le_abs_self z]
  linarith [neg_le_abs z]

theorem Guard.interval {s x₁ x₂ z : ℝ} (h₁ : Guard s u x₁) (h₂ : Guard s u x₂)
    (hz : z ∈ Set.uIcc x₁ x₂) : Guard s u z := by
  unfold Guard at *
  rcases Set.mem_uIcc.mp hz with ⟨h,h'⟩|⟨h,h'⟩ <;> split_ifs at * <;> linarith

theorem Decay.change {s : ℝ} (hg : Decay g₀ C) (hu : 0 ≤ u)
    (ht : Guard s u t) (hv : Guard s u v) :
    ‖g₀ t - g₀ v‖ ≤ C/(1+u)^4 * |t-v| := by
  rw [← Real.norm_eq_abs]
  exact (convex_uIcc v t).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => g₀.differentiable z)
    (fun z hz => hg.gradient z u hu (hv.interval ht hz).abs)
    Set.left_mem_uIcc Set.right_mem_uIcc

theorem Decay.uniform (hg : Decay g₀ C) (t : ℝ) : ‖g₀ t‖ ≤ C := by
  simpa using hg.bound t 0 le_rfl (by positivity)

theorem Decay.uniform_change (hg : Decay g₀ C) (t v : ℝ) :
    ‖g₀ t - g₀ v‖ ≤ C* |t-v| := by
  rw [← Real.norm_eq_abs]
  refine (convex_uIcc v t).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => g₀.differentiable z) (fun z _ => ?_) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa using hg.gradient z 0 le_rfl (by positivity)

end FourierModel

end
end
end Complements
