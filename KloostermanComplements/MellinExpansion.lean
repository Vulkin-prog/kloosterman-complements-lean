module

public import KloostermanComplements.IntegralMixture
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite character sums with integrable coefficient functions -/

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

structure Frequency where
  modulus : ℕ
  positive : NeZero modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive

def Frequency.term (r : Frequency) (l : ℕ) (V : ZMod p → ℂ) (t : ℝ) : ZMod p → ℂ :=
  let _ := r.positive
  piece l r.character V t

omit [NeZero p] in
theorem Frequency.bound (r : Frequency) (hv : UnitBound V) (l : ℕ) (t : ℝ) :
    UnitBound (r.term l V t) := by
  let _ := r.positive
  exact piece_unit hv l r.character t

omit [NeZero p] in
theorem Frequency.continuous (r : Frequency) (l : ℕ) (V : ZMod p → ℂ) (z : ZMod p) :
    Continuous (fun t => r.term l V t z) := by
  let _ := r.positive
  unfold term piece
  by_cases h : l ∣ z.val
  · simp only [ite_eq_left h,twist,additive]
    fun_prop
  simp only [ite_eq_right h]
  exact continuous_const

def window (T : ℝ) := Set.Icc (-T) T

structure Expansion (p R : ℕ) [NeZero p] (A K Q T : ℝ) (ι : Type*) where
  weight : ZMod p → ℂ
  inner : Interior A K weight
  front : Front weight
  indices : ℕ → Finset ι
  label : ℕ → ι → Frequency
  coeff : ℕ → ι → ℝ → ℂ
  conductors : ∀ l ∈ Icc 1 R, ∀ i ∈ indices l, l*(label l i).modulus ≤ R
  integrable : ∀ l ∈ Icc 1 R, ∀ i ∈ indices l,
    IntegrableOn (coeff l i) (window T) volume
  mass : ∀ l ∈ Icc 1 R,
    (∑ i ∈ indices l, ∫ t in window T, ‖coeff l i t‖) ≤ Q

variable (e : Expansion p R A K Q T ι)

def Expansion.component (s : ℕ → ι → Set ℝ) (l : ℕ) (z : ZMod p) :=
  ∑ i ∈ e.indices l, ∫ t in s l i, e.coeff l i t * (e.label l i).term l e.weight t z

def Expansion.part (s : ℕ → ι → Set ℝ) :=
  total R (e.component s)

def Expansion.full := e.part (fun _ _ => window T)

structure Selection (P : ℕ → ℝ → Prop) (s : ℕ → ι → Set ℝ) : Prop where
  measurable : ∀ l ∈ Icc 1 R, ∀ i ∈ e.indices l, MeasurableSet (s l i)
  subset : ∀ l ∈ Icc 1 R, ∀ i ∈ e.indices l, s l i ⊆ window T
  condition : ∀ l ∈ Icc 1 R, ∀ i ∈ e.indices l, ∀ t ∈ s l i, P (e.label l i).modulus t

variable {e} {s : ℕ → ι → Set ℝ}

theorem Selection.family (h : Selection e P s) :
    Family R A K Q T P (e.component s) := by
  intro l hl
  refine mixture_sum (e.indices l) (fun i z =>
    ∫ t in s l i, e.coeff l i t * (e.label l i).term l e.weight t z)
    (fun i => ∫ t in s l i, ‖e.coeff l i t‖) ?_ ?_
  · intro i hi
    let r := e.label l i
    refine mixture_integral_of_bounded (b := e.coeff l i) (f := r.term l e.weight)
      ((e.integrable l hl i hi).mono_set (h.subset l hl i hi))
      (fun z => (r.continuous l e.weight z).aestronglyMeasurable) ?_ ?_
    · refine (ae_restrict_mem (h.measurable l hl i hi)).mono fun t ht => ?_
      exact ⟨r.modulus,r.positive,r.character,t,e.weight,e.conductors l hl i hi,
        r.primitive,e.inner,e.front,abs_le.mpr (h.subset l hl i hi ht),
        h.condition l hl i hi t ht,rfl⟩
    rintro f ⟨d,hd,χ,t,V,_,_,hv,_,_,_,rfl⟩
    exact piece_unit hv.unit l χ t
  refine le_trans (sum_le_sum fun i hi => ?_) (e.mass l hl)
  have he : IntegrableOn (fun t => ‖e.coeff l i t‖) (window T) volume :=
    (e.integrable l hl i hi).norm
  exact setIntegral_mono_set he (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ ht => h.subset l hl i hi ht)

end Mellin

end
end
end Complements
