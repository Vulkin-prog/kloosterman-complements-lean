module

public import KloostermanComplements.Parabola
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A divisor cover for the zero products in the residue ring -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Spectrum Shifts Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q] {V W : ZMod q → ℂ} {ν : ℝ}

def multiples (q d : ℕ) [NeZero q] :=
  univ.filter fun x : ZMod q => d ∣ x.val

theorem multiples_bound {d : ℕ} (hd : d ∣ q) :
    #(multiples q d) ≤ q/d := by
  have he : multiples q d ⊆ (range (q/d)).image (fun n : ℕ => ((d*n:ℕ) : ZMod q)) := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    refine mem_image.mpr ⟨x.val/d,mem_range.mpr ?_,?_⟩
    · apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
      rw [Nat.mul_div_cancel' hh,Nat.mul_div_cancel' hd]
      exact x.val_lt
    rw [Nat.mul_div_cancel' hh,ZMod.natCast_zmod_val]
  exact (card_le_card he).trans (card_image_le.trans_eq (card_range _))

theorem zero_cover {x y : ZMod q} (he : x*y = 0) :
    ∃ d ∈ q.divisors, d ∣ x.val ∧ q/d ∣ y.val := by
  let d := Nat.gcd x.val q
  have hd : d ∣ q := Nat.gcd_dvd_right ..
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  refine ⟨d,Nat.mem_divisors.mpr ⟨hd,NeZero.ne q⟩,Nat.gcd_dvd_left ..,?_⟩
  have hx : q ∣ x.val*y.val :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by simp only [Nat.cast_mul,ZMod.natCast_zmod_val,he])
  have ht := Nat.dvd_gcd hx (dvd_mul_right q y.val)
  rw [Nat.gcd_mul_right] at ht
  apply (Nat.mul_dvd_mul_iff_left hp).mp
  rw [Nat.mul_div_cancel' hd]
  exact ht

theorem annihilator_le (x : ZMod q) :
    #(annihilator x) ≤ ∑ d ∈ q.divisors, if d ∣ x.val then d else 0 := by
  let T (d : ℕ) := if d ∣ x.val then multiples q (q/d) else ∅
  have hs : annihilator x ⊆ q.divisors.biUnion T := by
    intro y hy
    obtain ⟨d,hd,hx,he⟩ := zero_cover (mem_filter.mp hy).2
    refine mem_biUnion.mpr ⟨d,hd,?_⟩
    rw [show T d = multiples q (q/d) from ite_eq_left hx]
    exact mem_filter.mpr ⟨mem_univ _,he⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun d hd => ?_))
  by_cases hx : d ∣ x.val
  · have hh := (Nat.mem_divisors.mp hd).1
    have hp := Nat.pos_of_dvd_of_pos hh (NeZero.pos q)
    have hq : 0 < q/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hh) hp
    simp only [T,ite_eq_left hx]
    refine (multiples_bound (Nat.div_dvd_of_dvd hh)).trans_eq ?_
    exact Nat.div_eq_of_eq_mul_left hq (Nat.mul_div_cancel' hh).symm
  simp [T,hx]

theorem incidence_le (q : ℕ) [NeZero q] : incidence q ≤ q.divisors.card := by
  have he : ∑ x : ZMod q, #(annihilator x) ≤ q.divisors.card * q := by
    refine (sum_le_sum fun x _ => annihilator_le x).trans ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => q) ?_) (by simp)
    intro d hd
    rw [← sum_filter,sum_const,smul_eq_mul]
    have hh := (Nat.mem_divisors.mp hd).1
    exact (Nat.mul_le_mul_right d (multiples_bound hh)).trans_eq (Nat.div_mul_cancel hh)
  rw [incidence,Fintype.expect_eq_sum_div_card,ZMod.card,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))]
  exact_mod_cast he

end LocalCube

end
end
end Complements
