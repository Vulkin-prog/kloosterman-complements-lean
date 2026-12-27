module

public import KloostermanComplements.ColumnIdentity
public import KloostermanComplements.LowTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Checking all inputs of the finite column inequality for a single packet -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}
variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ}

def Setting.scaleU (w : Setting) := w.x^15400

theorem Model.prime_range (hf : Model w.M F f) :
    w.Y/w.height ≤ P ∧ (P:ℝ) ≤ w.height*w.Y := by
  have hm := w.lower_pos.trans_le w.mRange.1
  have hx := w.xp
  refine ⟨w.lower_full.trans (by linarith [hf.lower]),hf.upper.le.trans ?_⟩
  calc
    _ ≤ w.x*w.M := mul_le_mul_of_nonneg_right (by linarith [w.big]) hm.le
    _ ≤ w.x*(w.Y*w.x^5) := mul_le_mul_of_nonneg_left w.mRange.2 hx.le
    _ = w.upper := by unfold Setting.upper;ring
    _ ≤ _ := w.upper_small

namespace Stamped
variable (h : Stamped w p e)
include h

theorem lights : Light w (p.cuts w) 32 := h.first.faces_light.join h.last.faces_light

theorem ne_mod : NeZero (p.modulus w) :=
  ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero h.first.period_ne h.last.period_ne)⟩

theorem small_mod : (p.modulus w:ℝ) ≤ w.height := by
  rw [Packet.modulus,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact (h.first.period_small.mul h.last.period_small).top

theorem small_d : |((-p.D:ℤ):ℝ)| ≤ w.height := h.first.minor.neg.top.trans (w.hle (by decide))

theorem input [Fact P.Prime] (hf : Model w.M F f)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32) :
    Input w.Y w.height w.scaleU (p.cuts w) (h.quad hf) (-p.D) (restriction w p) :=
  ⟨hs,h.small_mod,neg_ne_zero.mpr h.first.d,h.small_d,hf.prime_range.1,hf.prime_range.2,
    h.lights.low,unit_restriction _ _,restricted_box _,h.heights hf,hu⟩

end Stamped

def ColumnEstimate (w : Setting) : Prop :=
  ∀ {d P : ℕ} [NeZero d] [Fact P.Prime] {D : ℤ} {s : Finset Face} {Q : Quad P}
    {g : Residue d → Residue d → ℂ},
    Input w.Y w.height w.scaleU s Q D g → s.card ≤ 32 →
      ‖columnSum (w.height*w.Y) s Q D g‖ ≤ w.x^2*rate w.Y w.scaleU

theorem mass_bound [Fact P.Prime] (hf : Model w.M F f)
    (hs : Scales w.Y w.height w.scaleU) (hu : gowersNorm 3 f ≤ 1/w.scaleU^32)
    (hc : ColumnEstimate w) (hp : p ∈ packets w) :
    ‖mass w p F‖ ≤ w.x^2*rate w.Y w.scaleU := by
  obtain ⟨e,he⟩ := mem_packets.mp hp
  let _ := he.ne_mod
  rw [he.column hf]
  exact hc (he.input hf hs hu) he.lights.count

end Amplification

end
end
end Complements
