module

public import KloostermanComplements.Ramanujan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single disjoint indexing set for primitive characters of bounded conductor -/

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

def group (d : ℕ) : Finset Frequency :=
  if hd : NeZero d then
    (primitive d).attach.image (fun i => ⟨d,hd,i.val,(mem_primitive _).mp i.property⟩)
  else ∅

theorem mem_group : f ∈ group d ↔ f.modulus = d := by
  rw [group]
  split_ifs with h
  · obtain ⟨m,hm,χ,hχ⟩ := f
    constructor
    · intro he
      obtain ⟨i,_,he⟩ := mem_image.mp he
      exact (congrArg Frequency.modulus he).symm
    · intro he
      change m = d at he
      subst m
      exact mem_image.mpr ⟨⟨χ,(mem_primitive _).mpr hχ⟩,mem_attach _ _,rfl⟩
  simp only [notMem_empty, false_iff]
  exact fun he => h (he ▸ f.positive)

def pool (R : ℕ) := (Icc 1 R).biUnion group

theorem mem_pool : f ∈ pool R ↔ f.modulus ≤ R := by
  rw [pool,mem_biUnion]
  constructor
  · rintro ⟨d,hd,hf⟩
    rw [mem_group.mp hf]
    exact (mem_Icc.mp hd).2
  intro h
  exact ⟨_,mem_Icc.mpr ⟨Nat.pos_of_ne_zero f.positive.out,h⟩,mem_group.mpr rfl⟩

theorem group_disjoint : (↑(Icc 1 R) : Set ℕ).PairwiseDisjoint group := by
  intro i _ j _ h
  exact disjoint_left.mpr fun _ hi hj => h ((mem_group.mp hi).symm.trans (mem_group.mp hj))

theorem sum_group (hd : 0 < d) (F : Frequency → E) :
    ∑ f ∈ group d, F f =
      ∑ i ∈ (primitive d).attach, F ⟨d,⟨hd.ne'⟩,i.val,(mem_primitive _).mp i.property⟩ := by
  rw [group,dite_eq_left (show NeZero d from ⟨hd.ne'⟩),sum_image]
  intro i _ j _ h
  cases i
  cases j
  cases h
  rfl

theorem sum_pool (F : Frequency → E) :
    ∑ f ∈ pool R, F f = ∑ d ∈ Icc 1 R, ∑ f ∈ group d, F f :=
  sum_biUnion group_disjoint

theorem divisors_as_filter (hq : q ∈ Icc 1 R) :
    q.divisors = (Icc 1 R).filter (· ∣ q) := by
  obtain ⟨hq,hR⟩ := mem_Icc.mp hq
  ext i
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hi,_⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hi hq,(Nat.le_of_dvd hq hi).trans hR⟩,hi⟩
  exact fun h => ⟨h.2,Nat.ne_of_gt hq⟩

theorem sum_multiples (hd : 0 < d) (F : ℕ → E) :
    ∑ q ∈ Icc 1 R with d ∣ q, F q =
      ∑ r ∈ Icc 1 R with r*d ≤ R, F (r*d) := by
  symm
  refine sum_bij (fun i _ => i*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hi).1 hd,hi'⟩,dvd_mul_left ..⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hd he
  intro q hq
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  obtain ⟨hq,hR⟩ := mem_Icc.mp hq
  refine ⟨q/d,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq h) hd,
    (Nat.div_le_self q d).trans hR⟩,?_⟩,Nat.div_mul_cancel h⟩
  rwa [Nat.div_mul_cancel h]

theorem sum_split_level (F : ℕ → ℕ → E) :
    ∑ q ∈ Icc 1 R, ∑ d ∈ q.divisors, F q d =
    ∑ r ∈ Icc 1 R, ∑ d ∈ Icc 1 R, if r*d ≤ R then F (r*d) d else 0 := by
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 R, if d ∣ q then F q d else 0 := by
      exact sum_congr rfl fun q hq => by rw [divisors_as_filter hq,sum_filter]
    _ = _ := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun d hd => by
        rw [← sum_filter,← sum_filter,sum_multiples (mem_Icc.mp hd).1]

end Model

end
end
end Complements
