module

public import KloostermanComplements.ProductCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction of the product average to a complete mean -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}
  {ℓ : ZMod p}

theorem dyad_lower (hm : 2 ≤ M) : M/2 ≤ (dyad M).card := by
  rw [dyad,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg
    (sub_nonneg.mpr (Int.floor_mono (show M ≤ 2*M by linarith))),Int.cast_sub]
  linarith [Int.lt_floor_add_one (2*M),Int.floor_le M]

theorem dyad_live (hm : 2 ≤ M) : (dyad M).Nonempty :=
  card_pos.mp (by exact_mod_cast (show (0:ℝ) < (dyad M).card by linarith [dyad_lower hm]))

theorem axis_live (hu : 1 ≤ U) : (Plane.axis U).Nonempty :=
  ⟨0,Plane.mem_axis.mpr (by simp;linarith)⟩

theorem product_mode [Fact p.Prime] (hp : Modulus p M N C S) (hl : ℓ ≠ 0)
    (F : ZMod p → ℝ) (hf : ∀ x, 0 ≤ F x) :
    (∑ z ∈ nonzeroPairs M N, F (ℓ * (productValue z:ZMod p))) ≤
      15*C*S * ∑ x, F x := by
  have he : ∑ ξ, F (ℓ*ξ) = ∑ x, F x :=
    Fintype.sum_equiv (Equiv.mulLeft₀ ℓ hl) _ _ fun _ => rfl
  rw [← he,mul_sum,← sum_fiberwise' (nonzeroPairs M N)
    (fun z => (productValue z:ZMod p)) (fun ξ => F (ℓ*ξ))]
  refine sum_le_sum fun ξ _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (product_count hp ξ) (hf _)

theorem product_split (hp : Modulus p M N C S) (F : ZMod p → ℝ) (ℓ : ZMod p) :
    (∑ i ∈ Plane.axis (2*N), ∑ m ∈ dyad M, F (ℓ*i*m)) =
      (dyad M).card*F 0 + ∑ z ∈ nonzeroPairs M N, F (ℓ * (productValue z:ZMod p)) := by
  have hi : 0 ∈ Plane.axis (2*N) := Plane.mem_axis.mpr (by simp;linarith [hp.np])
  rw [← add_sum_erase _ _ hi,nonzeroPairs,sum_product]
  simp only [productValue,Int.cast_mul,Int.cast_zero,mul_zero,zero_mul,mul_assoc,sum_const,
    nsmul_eq_mul]

theorem average_rows [Fact p.Prime] (hp : Modulus p M N C S) (hl : ℓ ≠ 0)
    (F : ZMod p → ℝ) (hf : ∀ x, 0 ≤ F x) (h0 : F 0 ≤ 1) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 m ∈ dyad M, F (ℓ*i*m)) ≤
      1/N + 15*C^2*S * 𝔼 x, F x := by
  have ha := axis_lower (show 1 ≤ 2*N by linarith [hp.hm,hp.mn])
  have hd := dyad_lower hp.hm
  have hnp := hp.np
  have hmp := hp.mp
  have hcp := hp.cp
  have hsp := hp.scale.pos
  have he : M*N ≤ (#(Plane.axis (2*N)):ℝ) * (dyad M).card :=
    le_trans (le_of_eq (by ring : _ = 2*N*(M/2))) (mul_le_mul ha hd (by positivity) (by positivity))
  have hr : (dyad M).card*F 0 ≤ (#(Plane.axis (2*N)):ℝ)*(dyad M).card*(1/N) := by
    refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h0) ?_
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hnp,mul_comm _ N]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc : (p:ℝ) ≤ C*((#(Plane.axis (2*N)):ℝ)*(dyad M).card) :=
    hp.upper.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left he hcp.le))
  have hup : 15*C*S*(∑ x, F x) ≤ (#(Plane.axis (2*N)):ℝ)*(dyad M).card*
      (15*C^2*S * 𝔼 x, F x) := by
    rw [← Fintype.card_mul_expect,ZMod.card]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
      (expect_nonneg fun x _ => hf x)) (by positivity)) ?_
    exact le_of_eq (by ring)
  refine le_of_mul_le_mul_left ?_ ((mul_pos hmp hnp).trans_le he)
  rw [mul_assoc,mul_expect,card_mul_expect]
  simp_rw [card_mul_expect]
  rw [product_split hp,mul_add]
  exact add_le_add hr ((product_mode hp hl F hf).trans hup)

end Products

end
end
end Complements
