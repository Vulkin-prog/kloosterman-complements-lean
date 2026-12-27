module

public import KloostermanComplements.ProductMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged contribution of the common set -/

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

structure Packets (p : ℕ) (M N S C B Q : ℝ) : Prop
    extends Modulus p M N C S where
  bp : 0 < B
  bn : B ≤ N
  q : 1 ≤ Q
  qx : Q ≤ M*N
  small : Q*(B^4)^37 < p
  fit : ∀ k ∈ caps Q, PacketRoom p (M/(k:ℤ)) N B (packetRadius M N S k)
  window : Width p (S/N)
  cover : Cover M N S (B^4) Q

def flat (g : ZMod p → ℂ) (B Q : ℝ) :=
  Q^2*B^313*gowersNorm 2 g ^ 4 ≤ 1

theorem bad_zero (hg : UnitBound g) (M N Z Q : ℝ) (y : ZMod p) :
    badMass M N Z Q (deltaPlus g y) ≤ 1 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)) (mass ?_)
  intro x
  rw [deltaPlus,norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans (hg _)

theorem product_common [Fact p.Prime] (hp : Packets p M N S C B Q)
    (hf : flat g B Q) :
    (𝔼 y, badMass M N (B^4) Q (deltaPlus g y)) ≤ 6*C/B := by
  have hc := hp.toModulus.cp
  have hb := hp.bp
  have hcnt := common_count hp.toModulus.mp hp.toModulus.np hp.hc hp.cover.zp hp.q hp.upper hp.small
  have hn := gowersNorm_nonneg 1 g
  unfold badMass
  rw [expect_sum_comm]
  simp_rw [full_mode]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun ξ _ => overlap_bound g ξ)) ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcnt (by positivity)).trans ?_
  rw [le_div_iff₀ hb,← pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity : 0 ≤ 6*C) hf)
  rw [show (4*78:ℕ) = 312 by decide,show B^313 = B^312*B from pow_succ _ _]
  ring

theorem bad_mean [Fact p.Prime] (hp : Packets p M N S C B Q)
    (hl : ℓ ≠ 0) (hg : UnitBound g) (hf : flat g B Q) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 m ∈ dyad M,
      badMass M N (B^4) Q (derivative g (ℓ*i) m)) ≤ 91*C^3*S/B := by
  have hb := hp.bp
  have hs := hp.scale.pos
  have hc := hp.toModulus.cp
  have he := average_rows hp.toModulus hl (fun y => badMass M N (B^4) Q (deltaPlus g y))
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (bad_zero hg _ _ _ _ _)
  have hi : 1 ≤ C^3*S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp.hc) hp.scale.one
  refine he.trans ((add_le_add (div_le_div_of_nonneg_left zero_le_one hb hp.bn)
    (mul_le_mul_of_nonneg_left (product_common hp hf) (by positivity))).trans ?_)
  exact le_trans (add_le_add (div_le_div_of_nonneg_right hi hb.le) le_rfl) (le_of_eq (by ring))

end Products

end
end
end Complements
