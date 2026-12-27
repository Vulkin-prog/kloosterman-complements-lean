module

public import KloostermanComplements.PeakEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform majorant for the Fourier derivatives of the small model -/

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

def allRows (H : ℕ) (K : ℝ) (ξ : ZMod p) :=
  ∑ m ∈ Icc 1 H, (m:ℝ)⁻¹ * ∑ a ∈ range m, kernel K (node m a) ξ

omit [NeZero p] in
theorem allRows_nn (hk : 1 ≤ K) (H : ℕ) (ξ : ZMod p) : 0 ≤ allRows H K ξ :=
  sum_nonneg fun m _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => kernel_nonneg hk _ _)

theorem kernel_tail (hk : 1 ≤ K) (hH : 0 < H) (x : ℝ) (ξ : ZMod p) :
    kernel K x ξ ≤ spike H K x ξ + 4*K*H^2/p := by
  have ht := zero_lt_one.trans_le hk
  unfold spike
  split
  · exact le_add_of_nonneg_right (by positivity)
  rename_i h
  have hn := lt_of_not_ge (show ¬ distZ (frac ξ - x) ≤ 1/(4*(H:ℝ)^2) from h)
  have he : 1/(4*(H:ℝ)^2)*p ≤ K + distZ (frac ξ-x)*p :=
    (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left ht.le)
  have hp := NeZero.pos p
  rw [zero_add,kernel]
  exact (div_le_div_of_nonneg_left ht.le (by positivity) he).trans_eq (by field_simp)

theorem rows_tail (hk : 1 ≤ K) (hH : 0 < H) (ξ : ZMod p) :
    allRows H K ξ ≤ peaks H K ξ + 4*K*H^3/p := by
  have he : 4*K*H^3/p = ∑ _m ∈ Icc 1 H, 4*K*H^2/p := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    ring
  rw [he,peaks,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hp : 0 < m := (mem_Icc.mp hm).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum
    (s := range m) (fun a _ => kernel_tail hk hH (node m a) ξ))
    (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_add,row]
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem allRows_sq (hk : 1 ≤ K) (hH : 0 < H) (p : ℕ) [NeZero p] :
    (∑ ξ : ZMod p, allRows H K ξ ^ 2) ≤
      32*K*harmonicMass H^3 + 32*K^2*H^6/p := by
  let T := 4*K*H^3/p
  have he (ξ : ZMod p) : allRows H K ξ ^ 2 ≤ 2*(peaks H K ξ)^2 + 2*T^2 := by
    refine (pow_le_pow_left₀ (allRows_nn hk H ξ) (rows_tail hk hH ξ) 2).trans ?_
    change (peaks H K ξ + T)^2 ≤ _
    nlinarith only [sq_nonneg (peaks H K ξ - T)]
  refine (sum_le_sum fun ξ _ => he ξ).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (peaks_square hk H p)
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq ?_
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  unfold T
  field_simp
  ring

theorem row_bill (hk : 1 ≤ K) (hH : 0 < H) (hp : K*H^6 ≤ (p:ℝ))
    (U : ℝ) : bill (fun ξ : ZMod p => U*allRows H K ξ) ≤
      32*U^2*K*((1+log H)^3 + 1) := by
  have hK := zero_lt_one.trans_le hk
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have he : 32*K^2*H^6/p ≤ 32*K := by
    rw [div_le_iff₀ h₀]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ 32*K))
  have hg := pow_le_pow_left₀ (harmonic_nn H) (harmonic_upper H) 3
  simp only [bill,mul_pow,← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((allRows_sq hk hH p).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 32*K)) he))
    (sq_nonneg U)).trans_eq ?_
  ring

end Peaks

end
end
end Complements
