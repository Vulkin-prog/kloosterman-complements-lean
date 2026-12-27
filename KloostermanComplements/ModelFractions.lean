module

public import KloostermanComplements.DistantResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduced rationals represented by unit residues, including the zero frequency -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open FreeNumerator (units unit_card unit_iff den_dvd den_pos denom numer num_unit num_frac)

abbrev RationalPoint := Σ _ : ℕ, ℕ

def fractions (R : ℕ) : Finset RationalPoint := (Icc 1 R).sigma FreeNumerator.units

def rationalPoint (s : RationalPoint) : ℝ := (s.2:ℝ)/s.1

variable {s v : RationalPoint}

theorem mem_fractions :
    s ∈ fractions R ↔ s.1 ∈ Icc 1 R ∧ s.2 < s.1 ∧ s.2.Coprime s.1 := by
  rw [fractions,mem_sigma,unit_iff]

theorem fractions_size (R : ℕ) : ((fractions R).card:ℝ) ≤ (R:ℝ)^2 := by
  suffices (fractions R).card ≤ R^2 by exact_mod_cast this
  rw [fractions,card_sigma]
  calc
    _ ≤ ∑ _ ∈ Icc 1 R, R := sum_le_sum fun d hd => (unit_card d).trans (mem_Icc.mp hd).2
    _ = _ := by simp [Nat.card_Icc,sq]

theorem fraction_range (hs : s ∈ fractions R) : 0 ≤ rationalPoint s ∧ rationalPoint s < 1 := by
  obtain ⟨_,hl,_⟩ := mem_fractions.mp hs
  have hp := Nat.zero_lt_of_lt hl
  exact ⟨by unfold rationalPoint; positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hl)⟩

theorem fraction_injective (hs : s ∈ fractions R) (hv : v ∈ fractions R)
    (he : rationalPoint s = rationalPoint v) : s = v := by
  obtain ⟨d,i⟩ := s
  obtain ⟨q,j⟩ := v
  obtain ⟨hd,h₁,h₂⟩ := mem_fractions.mp hs
  obtain ⟨hq,h₃,h₄⟩ := mem_fractions.mp hv
  change (i:ℝ)/d = (j:ℝ)/q at he
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hq' : 0 < q := (mem_Icc.mp hq).1
  have h : i*q = j*d := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp he
  have h₅ : d ∣ q := h₂.symm.dvd_of_dvd_mul_left (by rw [h];exact dvd_mul_left ..)
  have h₆ : q ∣ d := h₄.symm.dvd_of_dvd_mul_left (by rw [← h];exact dvd_mul_left ..)
  obtain rfl := Nat.dvd_antisymm h₅ h₆
  rw [Nat.eq_of_mul_eq_mul_right hd' h]

theorem fraction_exists (hd : d ∈ Icc 1 R) (m : ℤ) :
    ∃ s ∈ fractions R, Near (rationalPoint s - (m:ℝ)/d) 0 := by
  have hd' : 0 < d := (mem_Icc.mp hd).1
  let : NeZero d := ⟨hd'.ne'⟩
  let i := (m:ZMod d).val
  have he : denom d i ∈ Icc 1 R := mem_Icc.mpr
    ⟨den_pos hd' i,(Nat.le_of_dvd hd' (den_dvd d i)).trans (mem_Icc.mp hd).2⟩
  refine ⟨⟨denom d i,numer d i⟩,mem_sigma.mpr ⟨he,num_unit (ZMod.val_lt _)⟩,?_⟩
  change Near ((numer d i:ℝ)/denom d i - (m:ℝ)/d) 0
  rw [← num_frac hd' i]
  exact mod_div m

theorem major_point (hξ : ¬Minor X R ξ) :
    ∃ s ∈ fractions R, Near (ξ-rationalPoint s) ((R:ℝ)/X) := by
  unfold Minor at hξ
  push Not at hξ
  obtain ⟨d,hd,m,h⟩ := hξ
  obtain ⟨s,hs,hh⟩ := fraction_exists hd m
  refine ⟨s,hs,?_⟩
  simpa only [sub_sub_sub_cancel_right,add_zero] using (Near.abs h).sub hh

end FourierModel

end
end
end Complements
