module

public import KloostermanComplements.ProductMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean packet mass and the unrestricted zero increment -/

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

theorem dyad_mean (hm : 2 ≤ M) {F : ℤ → ℝ} (hl : 0 ≤ L)
    (hs : ∑ m ∈ dyad M, F m ≤ L*M) : (𝔼 m ∈ dyad M, F m) ≤ 2*L := by
  have hh : (0:ℝ) < (dyad M).card := (by linarith : 0 < M/2).trans_le (dyad_lower hm)
  rw [expect_eq_sum_div_card,div_le_iff₀ hh]
  exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_left (dyad_lower hm) hl])

theorem average_rows (hm : 2 ≤ M) (hn : 1 ≤ N) {F : ℤ → ℤ → ℝ} (hl : 0 ≤ L)
    (h₀ : ∀ m ∈ dyad M, F 0 m ≤ 1)
    (hs : ∑ i ∈ (Plane.axis (2*N)).erase 0, ∑ m ∈ dyad M, F i m ≤ L*(M*N)) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 m ∈ dyad M, F i m) ≤ L + 1/N := by
  have hp := zero_lt_one.trans_le hn
  have hc := axis_lower (show 1 ≤ 2*N by linarith)
  have he : (0:ℝ) < (Plane.axis (2*N)).card := by linarith
  have hd := dyad_lower hm
  have hh : (0:ℝ) < (dyad M).card := by linarith
  have ht := sum_le_card_nsmul _ _ _ h₀
  rw [nsmul_one] at ht
  have hu : M*N ≤ (Plane.axis (2*N)).card * ((dyad M).card:ℝ) :=
    le_trans (le_of_eq (by ring : _ = 2*N*(M/2))) (mul_le_mul hc hd (by linarith) he.le)
  have h₁ : 1 ≤ (Plane.axis (2*N)).card / N := (le_div_iff₀ hp).mpr (by linarith)
  rw [expect_eq_sum_div_card,div_le_iff₀ he]
  simp_rw [expect_eq_sum_div_card]
  rw [← sum_div,div_le_iff₀ hh,← sum_erase_add _ _ (show (0:ℤ) ∈ Plane.axis (2*N) by
    rw [Plane.mem_axis,Int.cast_zero,abs_zero];linarith)]
  refine (add_le_add hs ht).trans ?_
  have hi := mul_le_mul_of_nonneg_left hu hl
  have hj := mul_le_mul_of_nonneg_right h₁ hh.le
  simp only [div_eq_mul_inv] at hi hj ⊢
  linarith

theorem bad_mean [Fact p.Prime] (hp : Modulus p M N C S) (hθ : θ ≠ 0)
    (hz : 1 ≤ Z) (hq : 1 ≤ Q) (hl : Q*Z^37 < p) (hg : UnitBound g) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 m ∈ dyad M,
      badMass M N Z Q (derivative g (θ*(i:ZMod p)) m)) ≤
        288*C^3*S*Q^2*Z^78*gowersNorm 2 g ^ 4 + 1/N := by
  have hc := zero_lt_one.trans_le hp.hc
  have hs := zero_lt_one.trans_le hp.scale.one
  refine average_rows hp.hm (by linarith [hp.hm,hp.mn]) (by positivity)
    (fun _ _ => bad_le (derivative_unit hg _ _)) ?_
  exact (product_common hp hθ hz hq hl g).trans_eq (by ring)

theorem minor_mean (hp : Modulus p M N C S) (hb : 0 < B) (hq : 1 ≤ Q) (hl : Q ≤ M*N)
    (ht : ∀ k ∈ caps Q, PacketRoom p (M/(k:ℤ)) N B (packetRadius M N S k))
    (hg : UnitBound g) (θ : ZMod p) (b : ℝ) :
    (𝔼 m ∈ dyad M, minorWeight M N S B Q b g θ m) ≤ 26400*S/B := by
  have hm : 0 < M := by linarith [hp.hm]
  have hs := zero_lt_one.trans_le hp.scale.one
  have hh := (Real.log_le_log (zero_lt_one.trans_le hq) hl).trans hp.scale.log
  have hi := minor_sum hm hb hq ht hg θ b
  rw [show 26400*S/B = 2*(13200*S/B) by ring]
  refine dyad_mean hp.hm (by positivity) (hi.trans ?_)
  exact (mul_le_mul_of_nonneg_left (by linarith [hp.scale.one] : 1+log Q ≤ 2*S)
    (by positivity)).trans_eq (by ring)

end Products

end
end
end Complements
