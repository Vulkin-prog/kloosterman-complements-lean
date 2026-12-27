module

public import KloostermanComplements.WindowAtoms
public import KloostermanComplements.PeakTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single square-summable envelope for every shift of the low model -/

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

variable {l l' R d : ℕ} {F G : ZMod p → ℂ}
  {Z D M : ℝ} {χ : DirichletCharacter ℂ d}

open Shifts

def divisorPairs (R m : ℕ) :=
  ((Icc 1 R) ×ˢ (Icc 1 R)).filter (fun u => u.1 ∣ m ∧ u.2 ∣ m)

theorem divisorPairs_card (R : ℕ) (hm : 0 < m) (hd : (m.divisors.card:ℝ) ≤ D) :
    ((divisorPairs R m).card:ℝ) ≤ D^2 := by
  have he : divisorPairs R m ⊆ m.divisors ×ˢ m.divisors := by
    intro u hu
    obtain ⟨hl,hr⟩ := (mem_filter.mp hu).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hl,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hr,hm.ne'⟩⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card he)) ?_
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2

omit [NeZero p] in
theorem capBand_sum (hk : 1 ≤ K) (hd : ∀ m ∈ Icc 1 H, (Nat.divisors m).card ≤ D)
    (R : ℕ) (ξ : ZMod p) :
    (∑ u ∈ Icc 1 R ×ˢ Icc 1 R, capBand H u.1 u.2 K ξ) ≤ D^2 * allRows H K ξ := by
  unfold capBand allRows
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (divisorPairs_card R (mem_Icc.mp hm).1 (hd m hm))
    (band_nn hk m ξ)

theorem group_pairs (W : ℕ → ZMod p → ℂ) (R : ℕ) (z ξ : ZMod p) :
    ft (deltaPlus (fun x => ∑ l ∈ Icc 1 R, W l x) z) ξ =
      ∑ u ∈ Icc 1 R ×ˢ Icc 1 R, ft (cross (W u.1) (W u.2) z) ξ := by
  rw [sum_product]
  simp only [ft,deltaPlus,cross,star_sum,sum_mul,mul_sum,expect_sum_comm]
  rw [sum_comm]

def envelope (R : ℕ) (Z K M D : ℝ) (ξ : ZMod p) :=
  2*Z*M^2*D^2 * allRows (R^2) (2+2*K) ξ

theorem covers_sum {W : ℕ → ZMod p → ℂ}
    (hw : ∀ l ∈ Icc 1 R, Mixture (atoms p l R Z K) M (W l))
    (hz : 0 ≤ Z) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hd : ∀ m ∈ Icc 1 (R^2), (Nat.divisors m).card ≤ D) :
    Covers (fun x => ∑ l ∈ Icc 1 R, W l x) (envelope R Z K M D) := by
  intro z ξ
  rw [group_pairs]
  refine (norm_sum_le _ _).trans ?_
  unfold envelope
  rw [mul_assoc (2*Z*M^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (capBand_sum (show 1 ≤ 2+2*K by linarith) hd R ξ) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hl,hr⟩ := mem_product.mp hu
  exact blend_pair (hw _ hl) (hw _ hr) hz hk hm z ξ

theorem envelope_bill (hr : 0 < R) (hk : 0 ≤ K)
    (hp : (2+2*K)*(R:ℝ)^12 ≤ p) (Z M D : ℝ) :
    bill (p := p) (envelope R Z K M D) ≤
      128*Z^2*M^4*D^4*(2+2*K)*((1+log (R^2:ℕ))^3 + 1) := by
  have hb : (2+2*K)*((R^2:ℕ):ℝ)^6 ≤ p := by
    rwa [Nat.cast_pow,← pow_mul]
  refine (row_bill (by linarith) (pow_pos hr 2) hb (2*Z*M^2*D^2)).trans_eq ?_
  ring

end Peaks

end
end
end Complements
