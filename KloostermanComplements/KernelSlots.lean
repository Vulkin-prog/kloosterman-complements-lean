module

public import KloostermanComplements.RamanujanBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assigning the terms of a rescaled primitive Gauss sum to the divisors of the output -/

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

def scalar (l : ℕ) (s : Band) := density s * amplitude s.1 l s.2.character

theorem packet_slots (hs : s ∈ bands R) (z w : ℕ) :
    packet s z w = ∑ l ∈ Icc 1 R, if l ∣ z then
      if l ∣ s.1 then scalar l s * conj (score s w) * s.2.value (z/l) else 0
    else 0 := by
  have hr := (mem_bands.mp hs).1
  unfold packet
  conv_lhs => arg 1; arg 2; rw [score,divisorTrace,divisors_as_filter hr,sum_filter]
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun l _ => by
    unfold scalar Frequency.value
    split_ifs <;> ring

theorem kernel_slots (R z w : ℕ) :
    kernel R z w = ∑ l ∈ Icc 1 R, if l ∣ z then
      ∑ s ∈ slots R l, scalar l s * conj (score s w) * s.2.value (z/l)
    else 0 := by
  rw [resolve_kernel]
  trans (∑ s ∈ bands R, ∑ l ∈ Icc 1 R, if l ∣ z then
      if l ∣ s.1 then scalar l s * conj (score s w) * s.2.value (z/l) else 0
    else 0)
  · exact sum_congr rfl fun _ h => packet_slots h z w
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by
    by_cases h : l ∣ z
    · simp only [ite_eq_left h,slots,sum_filter]
    simp only [ite_eq_right h,sum_const_zero]

structure Series (ι : Type*) where
  support : Finset ι
  place : ι → ℕ
  amount : ι → ℂ

def input (U V : ℝ) (a b : ℤ → ℂ) : Series (ℤ × ℤ) where
  support := dyad U ×ˢ dyad V
  place u := u.1.toNat*u.2.toNat
  amount u := a u.1 * b u.2

def arch (T : ℝ) (W : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t in window T, W (t/T) * additive (t*u)

def smooth (S : Series ι) (R : ℕ) (X T : ℝ) (W Ψ : ℝ → ℂ) (z : ℕ) :=
  Ψ (z/X) * ∑ i ∈ S.support, S.amount i / (S.place i:ℂ) * kernel R z (S.place i) *
    arch T W (log z - log (S.place i))

def spectral (S : Series ι) (s : Band) (t : ℝ) :=
  ∑ i ∈ S.support, S.amount i / (S.place i:ℂ) * conj (score s (S.place i)) *
    additive (-(t * log (S.place i)))

def coeff (S : Series ι) (T : ℝ) (W : ℝ → ℂ) (l : ℕ) (s : Band) (t : ℝ) :=
  scalar l s * W (t/T) * spectral S s t

def Budget (S : Series ι) (R : ℕ) (T Q : ℝ) (W : ℝ → ℂ) : Prop :=
  ∀ l ∈ Icc 1 R, (∑ s ∈ slots R l, ∫ t in window T, ‖coeff S T W l s t‖) ≤ Q

end Model

end
end
end Complements
