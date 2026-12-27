module

public import KloostermanComplements.FamilySieve
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the full height integral from translated discrete grids -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Model

open Sampling.Cubes Spectrum Products Insertion Amplification Mellin Filter
open scoped BigOperators ComplexConjugate

variable {p R : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*}
open Plane MeasureTheory
variable {q d l r i j g k w z : ℕ} {f : Frequency} {s : Band}
  {W Ψ : ℝ → ℂ} {t u v : ℝ}

open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height
variable {L D : ℝ} {J : ℕ} {I : Finset ℕ}

def edge (J i : ℕ) := ((i:ℝ) - J)/128

theorem grid_partition {g : ℝ → ℝ} (hg : Continuous g) (J : ℕ) :
    (∫ t in edge J 0..edge J (2*J+1), g t) =
      ∫ t in (0:ℝ)..1/128, ∑ j ∈ heights J, g (t + j/128) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (a := edge J) (n := 2*J+1) (fun _ _ => hg.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (s := heights J) (fun j _ =>
      (show Continuous (fun t : ℝ => g (t+j/128)) by fun_prop).intervalIntegrable _ _),
    heights_range]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_comp_add_right]
  unfold edge
  push_cast
  ring_nf

theorem negative_grid {g : ℝ → ℝ} (hg : Continuous g) (hg₀ : ∀ t, 0 ≤ g t)
    (ht : 0 ≤ T) (hj : 128*T ≤ J)
    (h : ∀ t : ℝ, ∑ j ∈ heights J, g (-(t+j/128)) ≤ B) :
    ∫ t in window T, g t ≤ B/128 := by
  let f := fun t => g (-t)
  have hc : Continuous f := hg.comp continuous_neg
  have ha : edge J 0 ≤ -T := by unfold edge; push_cast; linarith
  have hb : T ≤ edge J (2*J+1) := by unfold edge; push_cast; linarith
  have hx : -T ≤ T := by linarith
  calc
    _ = ∫ t in window T, f t := by
      unfold Mellin.window f
      rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx,← intervalIntegral.integral_of_le hx,
        intervalIntegral.integral_comp_neg,neg_neg]
    _ ≤ ∫ t in Set.Icc (edge J 0) (edge J (2*J+1)), f t :=
      setIntegral_mono_set hc.integrableOn_Icc (Eventually.of_forall fun _ => hg₀ _)
        (Eventually.of_forall fun _ hx' => ⟨ha.trans hx'.1,hx'.2.trans hb⟩)
    _ = ∫ t in (0:ℝ)..1/128, ∑ j ∈ heights J, f (t + j/128) := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (ha.trans (hx.trans hb)),grid_partition hc]
    _ ≤ ∫ _ in (0:ℝ)..1/128, B :=
      intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _ => h t)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

end Model

end
end
end Complements
