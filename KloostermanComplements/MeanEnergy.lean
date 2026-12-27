module

public import KloostermanComplements.MeanMass
public import KloostermanComplements.DyadicScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean regular energy over all product increments -/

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

omit [NeZero p] in
theorem log_minor (hp : Packets p M N S C B Q) : 1 + log Q ≤ 2*S :=
  by linarith [hp.scale.one,(Real.log_le_log (zero_lt_one.trans_le hp.q)
    hp.qx).trans hp.scale.log]

theorem minor_mean (hp : Packets p M N S C B Q)
    (hg : UnitBound g) (b : ℝ) (θ : ZMod p) :
    (𝔼 m ∈ dyad M, minorWeight M N S B Q b g θ m) ≤ 26400*S/B := by
  have hb := hp.bp
  have hs := hp.scale.pos
  have hm := hp.toModulus.mp
  have hh := dyad_lower hp.hm
  have ht := minor_sum hm hb hp.q hp.fit hg θ b
  rw [expect_eq_sum_div_card,div_le_iff₀ (by linarith : 0 < (#(dyad M):ℝ))]
  refine ht.trans ((mul_le_mul_of_nonneg_left (log_minor hp) (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring : _ = 26400*S/B*(M/2)))
    (mul_le_mul_of_nonneg_left hh (by positivity))

theorem packet_average [Fact p.Prime] (hp : Packets p M N S C B Q)
    (hl : ℓ ≠ 0) (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 m ∈ dyad M, packetBill M N S B Q (b i) g (ℓ*i) m) ≤
      26500*C^3*S/B := by
  simp only [packetBill,expect_add_distrib]
  have hi := axis_live (show 1 ≤ 2*N by linarith [hp.hm,hp.mn])
  have ht := (expect_le_expect (s := Plane.axis (2*N))
    fun i _ => minor_mean hp hg (b i) (ℓ*i)).trans_eq (expect_const hi _)
  have hh := one_le_pow₀ (n := 3) hp.hc
  have hu : 26400*S/B ≤ 26409*C^3*S/B := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hp.scale.pos.le) hp.bp.le
    linarith
  exact (add_le_add (bad_mean hp hl hg hf) (ht.trans hu)).trans_eq (by ring)

theorem energy_average [Fact p.Prime] (hp : Packets p M N S C B Q)
    (hl : ℓ ≠ 0) (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ)
    (hh : 4*M < h) (hu : M ≤ U) (hu' : 32*U ≤ p) :
    (𝔼 i ∈ Plane.axis (2*N), 𝔼 y ∈ Plane.axis U, arcEnergy M N S Q
      (shifted (screen h M N S (b i) g (ℓ*i)) y)) ≤ 100000000*C^4*S^2/B := by
  have hc := hp.toModulus.cp
  have hs := hp.scale.pos
  have hb := hp.bp
  have hr : Resolution p M N S C :=
    ⟨hp.toModulus.mp,hp.toModulus.np,hp.scale.one,hp.hc,hp.upper⟩
  refine (expect_le_expect fun i _ => regular_energy hh hu (by linarith [hp.hm]) hu' hr
    hp.window hp.cover hg (b i) (ℓ*i)).trans ?_
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (packet_average hp hl hg hf b) (by positivity)).trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hb.le
  nlinarith only [show 0 ≤ C^4*S^2 by positivity]

end Products

end
end
end Complements
