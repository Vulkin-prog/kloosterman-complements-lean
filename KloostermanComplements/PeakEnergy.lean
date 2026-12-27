module

public import KloostermanComplements.HarmonicGcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The contribution from a single rational center at each frequency -/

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

def spike (H : ℕ) (K x : ℝ) (ξ : ZMod p) :=
  if close H x ξ then kernel K x ξ else 0

def row (H : ℕ) (K : ℝ) (m : ℕ) (ξ : ZMod p) :=
  (m:ℝ)⁻¹ * ∑ a ∈ range m, spike H K (node m a) ξ

def peaks (H : ℕ) (K : ℝ) (ξ : ZMod p) := ∑ m ∈ Icc 1 H, row H K m ξ

theorem spike_pair (hk : 1 ≤ K) (ha : a < m) (hb : b < n) (hm : m ≤ H) (hn : n ≤ H)
    (p : ℕ) [NeZero p] :
    (∑ ξ : ZMod p, spike H K (node m a) ξ * spike H K (node n b) ξ) ≤
      if a*n = b*m then 16*K else 0 := by
  by_cases he : a*n = b*m
  · have eq := (node_eq (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hb)).mpr he
    rw [ite_eq_left he,eq]
    refine le_trans (sum_le_sum fun ξ _ => ?_) (kernel_sq hk (node n b) p)
    rw [← sq,spike]
    split
    · exact le_rfl
    simpa using sq_nonneg (kernel K (node n b) ξ)
  rw [ite_eq_right he]
  exact (sum_eq_zero fun ξ _ => by
    unfold spike
    split_ifs with h₁ h₂
    · exact (he (equal_node ha hb hm hn h₁ h₂)).elim
    all_goals ring).le

theorem sum_pairs {α β τ : Type*} (r : Finset τ) (s : Finset α) (t : Finset β)
    (f : α → τ → ℝ) (g : β → τ → ℝ) :
    (∑ ξ ∈ r, (∑ a ∈ s, f a ξ) * (∑ b ∈ t, g b ξ)) =
      ∑ z ∈ s ×ˢ t, ∑ ξ ∈ r, f z.1 ξ * g z.2 ξ := by
  rw [sum_comm (s := s ×ˢ t)]
  exact sum_congr rfl fun ξ _ => by
    rw [sum_product]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]

theorem row_pair (hk : 1 ≤ K) (hm : m ∈ Icc 1 H) (hn : n ∈ Icc 1 H)
    (p : ℕ) [NeZero p] :
    (∑ ξ : ZMod p, row H K m ξ * row H K n ξ) ≤
      (m:ℝ)⁻¹ * (n:ℝ)⁻¹ * Nat.gcd m n * (16*K) := by
  have ht := zero_lt_one.trans_le hk
  let f (z : ℕ × ℕ) : ℝ := if z.1*n = z.2*m then 16*K else 0
  have hs : ∑ z ∈ range m ×ˢ range n, f z ≤ (Nat.gcd m n:ℝ) * (16*K) := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (coincidences_card (n := n) (mem_Icc.mp hm).1)) (by positivity)
  have he (ξ : ZMod p) : row H K m ξ * row H K n ξ =
      (m:ℝ)⁻¹ * (n:ℝ)⁻¹ * ((∑ a ∈ range m, spike H K (node m a) ξ) *
        ∑ b ∈ range n, spike H K (node n b) ξ) := by unfold row;ring
  simp_rw [he,← mul_sum]
  rw [mul_assoc ((m:ℝ)⁻¹ * (n:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_pairs univ (range m) (range n)
    (fun a ξ => spike H K (node m a) ξ) (fun b ξ => spike H K (node n b) ξ)]
  refine le_trans (sum_le_sum fun z hz => ?_) hs
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  exact spike_pair hk (mem_range.mp ha) (mem_range.mp hb) (mem_Icc.mp hm).2
    (mem_Icc.mp hn).2 p

theorem peaks_square (hk : 1 ≤ K) (H p : ℕ) [NeZero p] :
    (∑ ξ : ZMod p, peaks H K ξ ^ 2) ≤ harmonicMass H ^ 3 * (16*K) := by
  have ht := zero_lt_one.trans_le hk
  simp only [peaks,sq]
  rw [sum_pairs univ (Icc 1 H) (Icc 1 H) (row H K) (row H K),sum_product]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (gcd_energy H) (by positivity : 0 ≤ 16*K))
  simp only [sum_mul]
  exact sum_le_sum fun m hm => sum_le_sum fun n hn => row_pair hk hm hn p

end Peaks

end
end
end Complements
