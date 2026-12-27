module

public import KloostermanComplements.PeriodLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # An exact count for the convolution of two periodic spectra -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

variable {q r l d : ℕ} [NeZero q] [NeZero r] [NeZero l] [NeZero d]
  {V : ZMod q → ℂ} {W : ZMod r → ℂ} {F G : ZMod p → ℂ}
  {R S : ℝ} {a₁ a₂ : ℤ}

def solutions (q r : ℕ) (ξ : ZMod p) :=
  univ.filter fun η : ZMod p => (q:ZMod p)*η = 0 ∧ (r:ZMod p)*(η-ξ) = 0

theorem killed_repr (hd : d ∣ p) (hz : (d:ZMod p)*ξ = 0) :
    ∃ a ∈ range d, (((p/d)*a:ℕ):ZMod p) = ξ := by
  have hp := NeZero.pos p
  have ht := NeZero.pos d
  have hv := Nat.div_pos (Nat.le_of_dvd hp hd) ht
  have he : p ∣ d*ξ.val := (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_mul,ZMod.natCast_zmod_val,hz])
  have hi : p/d ∣ ξ.val := by
    apply (Nat.mul_dvd_mul_iff_left ht).mp
    rw [Nat.mul_div_cancel' hd]
    exact he
  refine ⟨ξ.val/(p/d),mem_range.mpr ?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p/d))
    rw [Nat.mul_div_cancel' hi,Nat.div_mul_cancel hd]
    exact ξ.val_lt
  rw [Nat.mul_div_cancel' hi,ZMod.natCast_zmod_val]

omit [NeZero q] [NeZero r] in
theorem killed_gcd (h₁ : (q:ZMod p)*ξ = 0) (h₂ : (r:ZMod p)*ξ = 0) :
    (Nat.gcd q r:ZMod p)*ξ = 0 := by
  have hd : p ∣ q*ξ.val := (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_mul,ZMod.natCast_zmod_val,h₁])
  have he : p ∣ r*ξ.val := (ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_mul,ZMod.natCast_zmod_val,h₂])
  have ht := Nat.dvd_gcd hd he
  rw [Nat.gcd_mul_right] at ht
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff _ _).mpr ht

omit [NeZero q] in
theorem solutions_card (hq : q ∣ p) (r : ℕ) (ξ : ZMod p) :
    #(solutions q r ξ) ≤ Nat.gcd q r := by
  by_cases hn : (solutions q r ξ).Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hy).2
    let d := Nat.gcd q r
    have hd : d ∣ p := (Nat.gcd_dvd_left q r).trans hq
    have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
    let f (i : ℕ) : ZMod p := (((p/d)*i:ℕ):ZMod p)+y
    have hs : solutions q r ξ ⊆ (range d).image f := by
      intro z hz
      obtain ⟨h₃,h₄⟩ := (mem_filter.mp hz).2
      have hq' : (q:ZMod p)*(z-y) = 0 := by rw [mul_sub,h₃,h₁,sub_self]
      have hr' : (r:ZMod p)*(z-y) = 0 := by
        rw [show z-y = (z-ξ)-(y-ξ) by ring,mul_sub,h₄,h₂,sub_self]
      obtain ⟨i,hi,he⟩ := killed_repr hd (killed_gcd hq' hr')
      exact mem_image.mpr ⟨i,hi,show f i = z by unfold f;rw [he,sub_add_cancel]⟩
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_range _))
  simp [not_nonempty_iff_eq_empty.mp hn]

omit [NeZero q] [NeZero r] in
theorem periodic_product (hq : q ∣ p) (hf : FourierBound q F U) (hg : FourierBound r G R)
    (ξ : ZMod p) :
    ‖ft (fun x => F x*star (G x)) ξ‖ ≤ (Nat.gcd q r:ℝ) * (U*R) := by
  have hu := (norm_nonneg _).trans (hf 0).1
  have hr := (norm_nonneg _).trans (hg 0).1
  let v (η : ZMod p) := ft F η * star (ft G (η-ξ))
  have he : ft (fun x => F x*star (G x)) ξ = ∑ η ∈ solutions q r ξ, v η := by
    rw [ft_product]
    refine (sum_subset (subset_univ (solutions q r ξ)) fun η _ hη => ?_).symm
    by_contra hn
    have hi := left_ne_zero_of_mul hn
    have hj : ft G (η-ξ) ≠ 0 := fun hh => hn (by rw [hh,star_zero,mul_zero])
    exact hη (mem_filter.mpr ⟨mem_univ _,(hf η).2 hi,(hg _).2 hj⟩)
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hi (η : ZMod p) : ‖v η‖ ≤ U*R := by
    unfold v
    rw [norm_mul,norm_star]
    exact mul_le_mul (hf _).1 (hg _).1 (norm_nonneg _) hu
  refine (sum_le_sum fun η _ => hi η).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (solutions_card hq r ξ)) (by positivity)

theorem lcm_product (h : Nat.lcm q r = p)
    (hf : FourierBound q F (R/q)) (hg : FourierBound r G (S/r)) (ξ : ZMod p) :
    ‖ft (fun x => F x*star (G x)) ξ‖ ≤ R*S/p := by
  have ht : q ∣ p := h ▸ Nat.dvd_lcm_left q r
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  have hr := NeZero.pos r
  have he : (Nat.gcd q r:ℝ)*p = (q:ℝ)*r := by
    rw [← h]
    exact_mod_cast Nat.gcd_mul_lcm q r
  refine (periodic_product ht hf hg ξ).trans_eq ?_
  field_simp
  linear_combination R*S*he

end Peaks

end
end
end Complements
