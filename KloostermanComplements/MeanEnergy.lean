module

public import KloostermanComplements.MeanMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform estimate for the mean regular energy of the differences -/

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

structure Packets (p : ℕ) (M N S C B Q : ℝ) : Prop
    extends Modulus p M N C S where
  bp : 0 < B
  bn : B ≤ N
  ql : 1 ≤ Q
  qu : Q ≤ M*N
  small : Q*(B^4)^37 < p
  test : ∀ k ∈ caps Q, PacketRoom p (M/(k:ℤ)) N B (packetRadius M N S k)
  window : Width p (S/N)
  cover : Cover M N S (B^4) Q

def flat (g : ZMod p → ℂ) (B Q : ℝ) :=
  Q^2*B^313*gowersNorm 2 g ^ 4 ≤ 1

theorem bad_budget (hc : 1 ≤ C) (hs : 1 ≤ S) (hp : 0 < B) (hb : B ≤ N)
    (hf : flat g B Q) :
    288*C^3*S*Q^2*(B^4)^78*gowersNorm 2 g ^ 4 + 1/N + 26400*S/B ≤
      30000*C^3*S/B := by
  have hc' := zero_lt_one.trans_le hc
  have hs' := zero_lt_one.trans_le hs
  have hh : 1 ≤ C^3 := one_le_pow₀ hc
  have he : 1 ≤ C^3*S := one_le_mul_of_one_le_of_one_le hh hs
  have hi := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) hp hb
  have hj : 288*C^3*S*Q^2*(B^4)^78*gowersNorm 2 g ^ 4 ≤ 288*C^3*S/B := by
    rw [le_div_iff₀ hp]
    exact (le_of_eq (by ring : _ = 288*C^3*S*(Q^2*B^313*gowersNorm 2 g ^ 4))).trans
      (mul_le_of_le_one_right (by positivity) hf)
  refine (add_le_add_left (add_le_add hj hi) _).trans ?_
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hh hs'.le]) hp.le

variable [Fact p.Prime] {ℓ : ZMod p}

theorem packet_average (hp : Packets p M N S C B Q) (hℓ : ℓ ≠ 0)
    (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 m ∈ dyad M, packetBill M N S B Q (b i) g (ℓ*i) m) ≤
      30000*C^3*S/B := by
  simp only [packetBill,expect_add_distrib]
  refine le_trans ?_ (bad_budget hp.hc hp.scale.one hp.bp hp.bn hf)
  exact add_le_add (bad_mean hp.toModulus hℓ hp.cover.zp hp.ql hp.small hg)
    (expect_le (axis_live (by linarith [hp.hm,hp.mn]))
      fun i _ => minor_mean hp.toModulus hp.bp hp.ql hp.qu hp.test hg _ _)

theorem energy_average (hp : Packets p M N S C B Q) (hℓ : ℓ ≠ 0)
    (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ)
    (hh : 4*M < h) (hu : M ≤ U) (hU : 32*U ≤ p) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 y ∈ Plane.axis U,
      arcEnergy M N S Q (shifted (screen h M N S (b i) g (ℓ*i)) y)) ≤
      100000000*C^4*S^2/B := by
  have hc := zero_lt_one.trans_le hp.hc
  have hs := zero_lt_one.trans_le hp.scale.one
  have hb := hp.bp
  have hr : Resolution p M N S C :=
    ⟨hp.cover.mp,hp.cover.np,hp.scale.one,hp.hc,hp.upper⟩
  have he := mul_le_mul_of_nonneg_left (packet_average hp hℓ hg hf b)
    (show 0 ≤ 3072*C*S by positivity)
  refine le_trans (le_trans ?_ he) ?_
  · rw [mul_expect]
    exact expect_le_expect fun i _ => regular_energy hh hu (by linarith [hp.hm]) hU hr
      hp.window hp.cover hg (b i) _
  exact le_trans (le_of_eq (by ring : _ = 92160000*C^4*S^2/B)) (by gcongr;norm_num)

end Products

end
end
end Complements
