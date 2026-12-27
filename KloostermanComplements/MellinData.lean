module

public import KloostermanComplements.SmoothCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficientwise formula with the cutoff in its original normalization -/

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

open Filter

variable {X S ε θ : ℝ}

open MeasureTheory

variable {ι : Type*}

variable {Ψ : ℝ → ℂ}

structure Coefficients (R : ℕ) (Q T : ℝ) (ι : Type*) where
  indices : ℕ → Finset ι
  label : ℕ → ι → Frequency
  coeff : ℕ → ι → ℝ → ℂ
  conductors : ∀ l ∈ Icc 1 R, ∀ i ∈ indices l, l*(label l i).modulus ≤ R
  integrable : ∀ l ∈ Icc 1 R, ∀ i ∈ indices l,
    IntegrableOn (coeff l i) (window T) volume
  mass : ∀ l ∈ Icc 1 R,
    (∑ i ∈ indices l, ∫ t in window T, ‖coeff l i t‖) ≤ Q

variable (b : Coefficients R Q T ι)

def Frequency.value (r : Frequency) (n : ℕ) := r.character (n:ZMod r.modulus)

def Coefficients.model (Ψ : ℝ → ℂ) (X : ℝ) (s : ℕ → ι → Set ℝ) (n : ℕ) :=
  Ψ (n/X) * ∑ l ∈ Icc 1 R, if l ∣ n then
    ∑ i ∈ b.indices l, ∫ t in s l i, b.coeff l i t *
      (b.label l i).value (n/l) * additive (t*log n) else 0

def Coefficients.realize (hc : Cutoff Ψ B) (hx : 0 < X)
    (hl : 4000*X ≤ p) (hu : (p:ℝ) ≤ 8000*X) (hm : B*Q ≤ M) :
    Expansion p R 16000 8000 M T ι where
  weight := sampled p Ψ B X
  inner := (hc.window hx hl hu).1
  front := (hc.window hx hl hu).2
  indices := b.indices
  label := b.label
  coeff := fun l i t => B * b.coeff l i t
  conductors := b.conductors
  integrable := fun l h i hi => (b.integrable l h i hi).const_mul _
  mass := by
    intro l h
    have hb := zero_le_one.trans hc.positive
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,integral_const_mul,
      ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (b.mass l h) hb).trans hm

theorem Coefficients.realize_part (hc : Cutoff Ψ B) (hx : 0 < X)
    (hl : 4000*X ≤ p) (hu : (p:ℝ) ≤ 8000*X) (hm : B*Q ≤ M)
    (s : ℕ → ι → Set ℝ) :
    (b.realize hc hx hl hu hm).part s = fun z : ZMod p => b.model Ψ X s z.val := by
  have hp := zero_lt_one.trans_le hc.positive
  have hn : (B:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  funext z
  rw [Expansion.part,total,model,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hd : l ∣ z.val
  · rw [ite_eq_left hd,mul_sum,Expansion.component]
    refine sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    let _ := (b.label l i).positive
    simp only [realize,Frequency.term,piece,ite_eq_left hd,twist,sampled,Frequency.value]
    field_simp
  simp [Expansion.component,realize,Frequency.term,piece,hd]

structure Restriction (P : ℕ → ℝ → Prop) (s : ℕ → ι → Set ℝ) : Prop where
  measurable : ∀ l ∈ Icc 1 R, ∀ i ∈ b.indices l, MeasurableSet (s l i)
  subset : ∀ l ∈ Icc 1 R, ∀ i ∈ b.indices l, s l i ⊆ window T
  condition : ∀ l ∈ Icc 1 R, ∀ i ∈ b.indices l, ∀ t ∈ s l i, P (b.label l i).modulus t

end Mellin

end
end
end Complements
