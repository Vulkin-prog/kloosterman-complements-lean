module

public import KloostermanComplements.DivisorPartition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From divisibility on a product to a pair of ordinary transforms -/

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
variable {c e : ℕ → ℂ}

def restricted (S : Series ι) (w : ℕ) (f : Frequency) (t : ℝ) :=
  ∑ i ∈ S.support, if w ∣ S.place i then S.amount i / (S.place i:ℂ) *
    conj (f.value (S.place i/w)) * additive (-(t*log (S.place i))) else 0

def twistEntry (a b : ℤ → ℂ) (w : ℕ) (f : Frequency) (t : ℝ) (i j : ℕ) :=
  a i * b j / ((i*j:ℕ):ℂ) * conj (f.value (i*j/w)) * additive (-(t*log (i*j:ℕ)))

theorem restricted_nat (hu : 0 ≤ U) (hv : 0 ≤ V)
    (a b : ℤ → ℂ) (w : ℕ) (f : Frequency) (t : ℝ) :
    restricted (input U V a b) w f t =
      ∑ i ∈ slab U, ∑ j ∈ slab V, if w ∣ i*j then twistEntry a b w f t i j else 0 := by
  simp only [restricted,input,sum_product,dyad_sum_nat hu,dyad_sum_nat hv,
    Int.toNat_natCast,twistEntry]
  rfl

def scaled (a : ℤ → ℂ) (d : ℕ) (i : ℕ) := a (d*i:ℕ)

def depleted (a : ℤ → ℂ) (d g : ℕ) (i : ℕ) :=
  if i.Coprime g then scaled a d i else 0

def linearEntry (c : ℕ → ℂ) (f : Frequency) (t : ℝ) (i : ℕ) :=
  ratio c i * (inverseFrequency f).value i * additive (-(t*log i))

def scalarPhase (w : ℕ) (t : ℝ) := additive (-(t*log w))/(w:ℂ)

theorem product_entry (hw : 0 < w) (hd : d*g = w) (hi : 0 < i) (hj : 0 < j)
    (a b : ℤ → ℂ) (f : Frequency) (t : ℝ) :
    (if i.Coprime g then twistEntry a b w f t (d*i) (g*j) else 0) =
    scalarPhase w t * (linearEntry (depleted a d g) f t i *
      linearEntry (scaled b g) f t j) := by
  have he : d*i*(g*j) = w*(i*j) := by rw [Nat.mul_mul_mul_comm,hd]
  have hlog : -(t*log ((w*(i*j):ℕ):ℝ)) =
      -(t*log w) + (-(t*log i) + -(t*log j)) := by
    rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  by_cases hc : i.Coprime g
  · rw [ite_eq_left hc,twistEntry,he,Nat.mul_div_cancel_left _ hw,hlog,
      additive_add,additive_add]
    simp only [linearEntry,scalarPhase,inverse_value]
    simp only [Frequency.value,Nat.cast_mul,
      map_mul,ratio,depleted,ite_eq_left hc,scaled]
    ring
  simp only [ite_eq_right hc,linearEntry,depleted,ratio,zero_mul,div_eq_mul_inv,mul_zero]

def side (U : ℝ) (d : ℕ) (c : ℕ → ℂ) (f : Frequency) :=
  transform (slab (U/d)) (ratio c) (inverseFrequency f)

theorem side_continuous (U : ℝ) (d : ℕ) (c : ℕ → ℂ) (f : Frequency) :
    Continuous (side U d c f) := transform_continuous ..

theorem slab_pos (hu : 0 ≤ U) (hi : i ∈ slab U) : 0 < i := by
  exact_mod_cast hu.trans_lt (slab_block hu i hi).1

theorem factor_restricted (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 < w)
    (a b : ℤ → ℂ) (f : Frequency) (t : ℝ) :
    restricted (input U V a b) w f t =
      ∑ d ∈ w.divisors, scalarPhase w t * (side U d (depleted a d (w/d)) f t *
        side V (w/d) (scaled b (w/d)) f t) := by
  rw [restricted_nat hu hv,partition_slabs hu hv hw]
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  conv_rhs =>
    unfold side transform
    rw [sum_mul,mul_sum]
    simp only [mul_sum]
  exact sum_congr rfl fun _ hi => sum_congr rfl fun _ hj =>
    product_entry hw h (slab_pos (by positivity) hi) (slab_pos (by positivity) hj) a b f t

end Model

end
end
end Complements
