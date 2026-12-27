module

public import KloostermanComplements.TwinAverage
public import KloostermanComplements.MovingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fourth moment of the normalized three-slope bilinear average -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {M N S C : ℝ} {a d ℓ β ξ : ZMod p}
  {m n h : ℤ} {F G H : ZMod p → ℂ} {A B : ℤ → ℂ}

def shortSet (M : ℝ) (p : ℕ) [NeZero p] := dyad M ×ˢ (univ : Finset (ZMod p))

def pairedBlock (G H : ZMod p → ℂ) (a : ZMod p) (z : ℤ × ZMod p) (n : ℤ) :=
  linearPair G H a z.1 n z.2

def block (M N : ℝ) (A B : ℤ → ℂ) (F G H : ZMod p → ℂ) (a : ZMod p) :=
  𝔼 n ∈ dyad N, B n * (𝔼 z ∈ shortSet M p, (A z.1 * F z.2) * pairedBlock G H a z n)

theorem block_gram (M : ℝ) (G H : ZMod p → ℂ) (a : ZMod p) (n h : ℤ) :
    gram (shortSet M p) (fun n z => pairedBlock G H a z n) (n+h,n) =
      𝔼 m ∈ dyad M, edge G H a h m n := by
  rw [gram,shortSet,expect_product]
  exact expect_congr rfl fun m _ => pair_diff G H a h m n

theorem block_fourth (hm : 2 ≤ M) (hn : 2 ≤ N)
    (ha : ∀ i ∈ dyad M, ‖A i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖B j‖ ≤ 1)
    (hf : UnitBound F) (G H : ZMod p → ℂ) (a : ZMod p) :
    ‖block M N A B F G H a‖^4 * (#(dyad N) : ℝ)^2 ≤
      ∑ h ∈ Plane.axis (2*N), ∑ n ∈ joint N h, ‖𝔼 m ∈ dyad M, edge G H a h m n‖^2 := by
  have ht (z : ℤ × ZMod p) (hz : z ∈ shortSet M p) : ‖A z.1 * F z.2‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha z.1 (mem_product.mp hz).1)).trans (hf _)
  have he := weighted_fourth ((dyad_live hm).product univ_nonempty) (dyad_live hn)
    ht hb (pairedBlock G H a)
  have hc : (0:ℝ) < #(dyad N) := by exact_mod_cast card_pos.mpr (dyad_live hn)
  rw [expect_eq_sum_div_card _ (fun y => ‖gram _ _ y‖^2),card_product,Nat.cast_mul,← sq,
    le_div_iff₀ (by positivity)] at he
  refine he.trans_eq ?_
  refine (paired_sum (by linarith : 1 ≤ N) (fun u v =>
    ‖gram (shortSet M p) (fun j i => pairedBlock G H a i j) (u,v)‖^2)).trans ?_
  simp only [block_gram]

theorem area_ratio (hn : 2 ≤ N) :
    (#(Plane.axis (2*N)) : ℝ)*N ≤ 24*(#(dyad N) : ℝ)^2 := by
  have hc := Plane.axis_size (show 1 ≤ 2*N by linarith)
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ N/2) (dyad_lower hn) 2
  nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ N)]

theorem block_bound (hm : 2 ≤ M) (hn : 2 ≤ N) (hs : 0 < S)
    (ha : ∀ i ∈ dyad M, ‖A i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖B j‖ ≤ 1)
    (hf : UnitBound F) (hg : UnitBound G) (hh : UnitBound H) (a : ZMod p) :
    ‖block M N A B F G H a‖^4 ≤
      24*(1/(2*S) + 2*moving M N S H (a+1) (best M N S H (a+1))) := by
  have hi := axis_live (show 1 ≤ 2*N by linarith)
  have hc : (0:ℝ) < #(dyad N) := by exact_mod_cast card_pos.mpr (dyad_live hn)
  have hn' : 1 ≤ N := by linarith
  have he := (block_fourth hm hn ha hb hf G H a).trans
    (sum_le_sum fun h _ => edge_square hn' hs hm hg hh a h)
  rw [← card_mul_expect,← mul_expect,expect_add_distrib,expect_const hi,
    ← mul_expect,← mul_assoc] at he
  have hnn : 0 ≤ moving M N S H (a+1) (best M N S H (a+1)) :=
    expect_nonneg fun _ _ => share_nn
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hc)
  exact he.trans ((mul_le_mul_of_nonneg_right (area_ratio hn)
    (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnn))).trans_eq (by ring))

end Products

end
end
end Complements
