module

public import KloostermanComplements.MellinExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary measurable restrictions and a complementary pair of windows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

open MeasureTheory

variable {ι : Type*}
variable {e : Expansion p R A K Q T ι} {s : ℕ → ι → Set ℝ}

theorem Expansion.integrable_term (e : Expansion p R A K Q T ι)
    {l : ℕ} (hl : l ∈ Icc 1 R) {i : ι} (hi : i ∈ e.indices l) (z : ZMod p) :
    IntegrableOn (fun t => e.coeff l i t * (e.label l i).term l e.weight t z)
      (window T) volume := by
  have ha := e.integrable l hl i hi
  refine ha.norm.mono' (ha.aestronglyMeasurable.mul
    ((e.label l i).continuous l e.weight z).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((e.label l i).bound e.inner.unit _ t z)

theorem Selection.split (h : Selection e P s) :
    e.full = e.part s + e.part (fun l i => window T \ s l i) := by
  funext z
  simp only [Expansion.full,Expansion.part,total,Expansion.component,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun l hl => sum_congr rfl fun i hi => ?_
  rw [setIntegral_sdiff (h.measurable l hl i hi) (e.integrable_term hl hi z) (h.subset l hl i hi),
    add_sub_cancel]

def lowWindow (e : Expansion p R A K Q T ι) (Z : ℝ) (l : ℕ) (i : ι) :=
  window T ∩ {t | small Z (e.label l i).modulus t}

def highWindow (e : Expansion p R A K Q T ι) (Z : ℝ) (l : ℕ) (i : ι) :=
  window T \ lowWindow e Z l i

theorem select_low (e : Expansion p R A K Q T ι) (Z : ℝ) :
    Selection e (small Z) (lowWindow e Z) := by
  refine ⟨?_,fun _ _ _ _ => Set.inter_subset_left,fun _ _ _ _ _ ht => ht.2⟩
  intro l _ i _
  refine MeasurableSet.inter measurableSet_Icc ?_
  by_cases hd : ((e.label l i).modulus:ℝ) ≤ Z
  · simp only [small,hd,true_and]
    exact measurableSet_le continuous_abs.measurable measurable_const
  simp [small,hd]

theorem select_high (e : Expansion p R A K Q T ι) (Z : ℝ) :
    Selection e (large Z) (highWindow e Z) := by
  refine ⟨fun l hl i hi => MeasurableSet.diff measurableSet_Icc
    ((select_low e Z).measurable l hl i hi),fun _ _ _ _ => Set.sdiff_subset,?_⟩
  intro l _ i _ t ht
  by_contra hn
  unfold large at hn
  exact ht.2 ⟨ht.1,(lt_of_not_ge (not_or.mp hn).1).le,
    (lt_of_not_ge (not_or.mp hn).2).le⟩

theorem low_high (e : Expansion p R A K Q T ι) (Z : ℝ) :
    e.full = e.part (lowWindow e Z) + e.part (highWindow e Z) :=
  (select_low e Z).split

theorem high_measurable (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (h : Selection e (large Z) s) :
    gowersNorm 3 (e.part s) ≤ 2*Q^3*Z^(-(1/128):ℝ) :=
  large_mellin b hz hZ h.family

theorem lemma_thirteen (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (h : Selection e (large Z) s) :
    gowersNorm 3 (e.part s) ≤ 2*Q^3*Z^(-(1/75264):ℝ) :=
  large_paper b hz hZ h.family

end Mellin

end
end
end Complements
