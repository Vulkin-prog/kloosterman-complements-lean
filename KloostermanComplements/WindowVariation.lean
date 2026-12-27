module

public import KloostermanComplements.PeriodAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier decay from discrete variation with both endpoints included -/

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

def weightSum (p : ℕ) (u : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range p, u i * z^i

def variation (p : ℕ) (u : ℕ → ℂ) :=
  ‖u 0‖ + ‖u p‖ + ∑ i ∈ range p, ‖u (i+1)-u i‖

structure Window (p : ℕ) (K : ℝ) (u : ℕ → ℂ) : Prop where
  bounded : ∀ i ∈ range p, ‖u i‖ ≤ 1
  smooth : variation p u ≤ K

variable {u : ℕ → ℂ} {c : ℂ}

theorem summation (p : ℕ) (u : ℕ → ℂ) (c : ℂ) :
    weightSum p u c * (1-c) = (u 0 - u p * c^p) +
      ∑ i ∈ range p, (u (i+1)-u i)*c^(i+1) := by
  have he := sum_range_sub' (fun i => u i*c^i) p
  simp only [pow_zero,mul_one] at he
  rw [← he,weightSum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [pow_succ];ring

theorem variation_bound (p : ℕ) (u : ℕ → ℂ) (hc : ‖c‖ = 1) :
    ‖weightSum p u c‖ * ‖1-c‖ ≤ variation p u := by
  rw [← norm_mul,summation,variation]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq ?_)
    ((norm_sum_le _ _).trans_eq ?_))
  · simp [norm_pow,hc]
  exact sum_congr rfl fun i _ => by simp [norm_pow,hc]

omit [NeZero p] in
theorem trivial_bound (hw : Window p K u) (hc : ‖c‖ = 1) :
    ‖weightSum p u c‖ ≤ p := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun i hi => ?_).trans_eq (by simp)
  simpa only [norm_mul,norm_pow,hc,one_pow,mul_one] using hw.bounded i hi

theorem chord_bound (y : ℝ) : distZ y ≤ ‖1-star (additive y)‖ := by
  have hh : ‖1-star (additive y)‖ = ‖FreeNumerator.phase y - 1‖ := by
    rw [norm_sub_rev,← star_one (R := ℂ),← star_sub,norm_star,star_one]
    rfl
  rw [hh]
  refine le_trans ?_ (FreeNumerator.chord y)
  change |y-round y| ≤ 4*|y-round y|
  linarith [abs_nonneg (y-round y:ℝ)]

theorem window_decay (hw : Window p K u) (hk : 1 ≤ K) (x : ℝ) (ξ : ZMod p) :
    ‖weightSum p u (star (additive (frac ξ - x))) / p‖ ≤ 2*kernel K x ξ := by
  let c := star (additive (frac ξ - x))
  have hp := NeZero.pos p
  have ht := zero_lt_one.trans_le hk
  have hd : 0 ≤ distZ (frac ξ - x) := abs_nonneg _
  have hc : ‖c‖ = 1 := (norm_star _).trans (FreeNumerator.phase_norm _)
  have he : ‖weightSum p u c‖ * distZ (frac ξ - x) ≤ K :=
    (mul_le_mul_of_nonneg_left (chord_bound _) (norm_nonneg _)).trans
      ((variation_bound p u hc).trans hw.smooth)
  have h₁ := mul_le_mul_of_nonneg_right (trivial_bound hw hc) ht.le
  have h₂ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) p)
  rw [norm_div,Complex.norm_natCast,kernel,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  change ‖weightSum p u c‖ * _ ≤ _
  nlinarith only [h₁,h₂]

theorem two_waves (η : ZMod q) (ξ : ZMod p) (i : ℕ) :
    wave η i * star (wave ξ i) = star (additive (frac ξ - frac η)) ^ i := by
  have he (r : ℕ) [NeZero r] (t : ZMod r) :
      wave t i = FreeNumerator.phase (frac t) ^ i := by
    have hh := wave_frac t (i:ℤ)
    rw [Int.cast_natCast,Int.cast_natCast] at hh
    exact hh.trans (FreeNumerator.phase_nat_mul _ _)
  change _ = star (FreeNumerator.phase (frac ξ - frac η))^i
  rw [he,he,FreeNumerator.phase_sub]
  simp only [← Complex.star_def,star_mul,star_star,mul_pow,star_pow]

end Peaks

end
end
end Complements
