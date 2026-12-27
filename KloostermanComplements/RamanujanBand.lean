module

public import KloostermanComplements.FrequencyPool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conductor band of the truncated sum of Ramanujan kernels -/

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
open PrimeVariance
variable {q d l r i j g k w z : ℕ} {f : Frequency} {E : Type*} [AddCommMonoid E]

abbrev Band := ℕ × Frequency

def bands (R : ℕ) : Finset Band :=
  ((Icc 1 R) ×ˢ pool R).filter fun s => s.1 * s.2.modulus ≤ R

def slots (R l : ℕ) : Finset Band := (bands R).filter (fun s => l ∣ s.1)

theorem mem_bands {s : Band} : s ∈ bands R ↔
    s.1 ∈ Icc 1 R ∧ s.2 ∈ pool R ∧ s.1*s.2.modulus ≤ R := by
  rw [bands,mem_filter,mem_product,and_assoc]

theorem slot_conductor {s : Band} (h : s ∈ slots R l) : l*s.2.modulus ≤ R := by
  obtain ⟨hb,hd⟩ := mem_filter.mp h
  obtain ⟨hr,_,hR⟩ := mem_bands.mp hb
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (mem_Icc.mp hr).1 hd)).trans hR

def density (s : Band) : ℂ := (s.2.modulus:ℂ)/(s.1*s.2.modulus).totient
def score (s : Band) (z : ℕ) := divisorTrace s.1 s.2.character z
def packet (s : Band) (z w : ℕ) := density s * score s z * conj (score s w)
def kernel (R z w : ℕ) := ∑ q ∈ Icc 1 R, ramanujan q z w

theorem projected_group (hd : 0 < d) (r z w : ℕ) :
    ∑ f ∈ group d, packet (r,f) z w =
      ∑ ψ ∈ primitive d, projection (r*d) d ψ z w := by
  rw [sum_group hd,← sum_attach (primitive d) (fun ψ => projection (r*d) d ψ z w)]
  exact sum_congr rfl fun i _ => by
    simp only [packet,score,density,projection,Nat.mul_div_cancel _ hd]

theorem resolve_kernel (R z w : ℕ) :
    kernel R z w = ∑ s ∈ bands R, packet s z w := by
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ q.divisors, ∑ ψ ∈ primitive d,
          projection q d ψ z w := by
      refine sum_congr rfl fun q hq => ?_
      let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
      exact ramanujan_conductor z w
    _ = _ := by
      rw [sum_split_level,bands,sum_filter,sum_product]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_pool]
      refine sum_congr rfl fun d hd => ?_
      by_cases h : r*d ≤ R
      · rw [ite_eq_left h,← projected_group (mem_Icc.mp hd).1]
        exact sum_congr rfl fun f hf => (ite_eq_left (show r*f.modulus ≤ R from
          (mem_group.mp hf).symm ▸ h)).symm
      rw [ite_eq_right h]
      symm
      exact sum_eq_zero fun f hf => ite_eq_right (show ¬r*f.modulus ≤ R from
        by rw [mem_group.mp hf]; exact h)

end Model

end
end
end Complements
