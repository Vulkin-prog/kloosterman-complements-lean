module

public import KloostermanComplements.BlockEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact disjoint decomposition of a divisibility condition on a product -/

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

theorem nat_dyad (hu : 0 ≤ U) : (i:ℤ) ∈ dyad U ↔ i ∈ slab U := by
  rw [mem_dyad,mem_slab hu,Int.cast_natCast]

theorem dyad_positive (hu : 0 ≤ U) (hm : m ∈ dyad U) : 0 < m := by
  exact_mod_cast hu.trans_lt (mem_dyad.mp hm).1

theorem dyad_sum_nat {E : Type*} [AddCommMonoid E] (hu : 0 ≤ U) (H : ℤ → E) :
    ∑ i ∈ dyad U, H i = ∑ i ∈ slab U, H i := by
  symm
  refine sum_nbij' (fun i => (i:ℤ)) Int.toNat ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => (nat_dyad hu).mpr h
  · intro j hj
    rw [← nat_dyad hu,Int.toNat_of_nonneg (dyad_positive hu hj).le]
    exact hj
  · exact fun _ _ => Int.toNat_natCast _
  exact fun _ h => Int.toNat_of_nonneg (dyad_positive hu h).le

theorem scale_slab (hu : 0 ≤ U) (hd : 0 < d) :
    d*i ∈ slab U ↔ i ∈ slab (U/d) := by
  rw [mem_slab hu,mem_slab (by positivity),Nat.cast_mul,
    div_lt_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (d:ℝ)]

theorem slab_multiples {E : Type*} [AddCommMonoid E] (hu : 0 ≤ U) (hd : 0 < d)
    (H : ℕ → E) :
    (∑ i ∈ slab U with d ∣ i, H i) = ∑ i ∈ slab (U/d), H (d*i) := by
  symm
  refine sum_bij (fun i _ => d*i) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hi => mem_filter.mpr ⟨(scale_slab hu hd).mpr hi,dvd_mul_right ..⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact ⟨i/d,(scale_slab hu hd).mp (by rwa [Nat.mul_div_cancel' h]),Nat.mul_div_cancel' h⟩

theorem gcd_partition (hw : 0 < w) (i j : ℕ) {E : Type*} [AddCommMonoid E]
    (H : ℕ → ℕ → E) :
    (if w ∣ i*j then H i j else 0) = ∑ d ∈ w.divisors,
      if d ∣ i then if (i/d).Coprime (w/d) then
        if w/d ∣ j then H i j else 0 else 0 else 0 := by
  let k := Nat.gcd i w
  have ha : k ∣ i := Nat.gcd_dvd_left ..
  have hb : k ∣ w := Nat.gcd_dvd_right ..
  have hk := Nat.pos_of_dvd_of_pos hb hw
  have hc : (i/k).Coprime (w/k) := Nat.coprime_div_gcd_div_gcd hk
  have he : w ∣ i*j ↔ w/k ∣ j := by
    have hu : w ∣ i*j ↔ w/k ∣ i/k*j := by
      conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hk,← Nat.mul_assoc,Nat.mul_div_cancel' ha,
        Nat.mul_div_cancel' hb]
    rw [hu]
    exact ⟨hc.symm.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  rw [sum_eq_single_of_mem k (Nat.mem_divisors.mpr ⟨hb,hw.ne'⟩),ite_eq_left ha,ite_eq_left hc]
  · simp only [he]
  intro d hd hne
  split_ifs with h₁ h₂ h₃
  · exfalso
    apply hne
    have h₀ := Nat.dvd_of_mem_divisors hd
    calc
      d = d * Nat.gcd (i/d) (w/d) := by rw [h₂.gcd_eq_one,mul_one]
      _ = k := by rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₀]
  all_goals rfl

theorem partition_slabs {E : Type*} [AddCommMonoid E] (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hw : 0 < w) (H : ℕ → ℕ → E) :
    (∑ i ∈ slab U, ∑ j ∈ slab V, if w ∣ i*j then H i j else 0) =
    ∑ d ∈ w.divisors, ∑ i ∈ slab (U/d), ∑ j ∈ slab (V/(w/d:ℕ)),
      if i.Coprime (w/d) then H (d*i) (w/d*j) else 0 := by
  simp_rw [gcd_partition hw _ _ H,sum_comm (s := slab V) (t := w.divisors)]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.pos_of_mem_divisors hd
  have he := Nat.div_pos (Nat.le_of_dvd hw (Nat.dvd_of_mem_divisors hd)) hd'
  simp only [sum_ite_irrel, sum_const_zero]
  rw [← sum_filter,slab_multiples hu hd']
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_div_cancel_left _ hd']
  by_cases h : i.Coprime (w/d)
  · simp only [ite_eq_left h]
    rw [← sum_filter,slab_multiples hv he]
  simp only [ite_eq_right h]

end Model

end
end
end Complements
