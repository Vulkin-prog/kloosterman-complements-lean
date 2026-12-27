module

public import KloostermanComplements.PacketLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every divided row has the required length -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p R T h : ℕ} {M N S C D B Z Q : ℝ} {k : ℕ} {q : ℤ}

namespace Growth
variable (w : Growth p M N S C D B Q)
include w

theorem fitting (hk : k ∈ caps Q) : PacketRoom p (M/(k:ℤ)) N B (packetRadius M N S k) := by
  obtain ⟨hl,hu⟩ := mem_caps.mp hk
  have hp : (0:ℤ) < k := by exact_mod_cast hl
  have hv : (1:ℝ) ≤ (k:ℤ) := by exact_mod_cast hp
  have ht := zero_lt_one.trans_le hv
  have hm := w.mp
  have hn := w.np
  have hb := w.bp
  have hs := w.sp
  refine ⟨hb,w.threshold,?_,(div_le_self hm.le hv).trans w.mn,?_,
    w.packet_window hp (by simpa only [Int.cast_natCast] using hu)⟩
  · rw [← pow_mul,le_div_iff₀ ht,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by simpa only [Int.cast_natCast] using hu)
      (by positivity)).trans w.room
  have hi : 32*S ≤ B^4 := by
    refine le_trans (mul_le_mul (show 32 ≤ B by linarith [w.sb,w.big]) w.sb hs.le hb.le) ?_
    rw [← sq]
    exact pow_le_pow_right₀ w.bone (by decide)
  unfold packetRadius
  field_simp
  linarith

theorem packets : Packets p M N S C B Q := by
  have hi := le_mul_of_one_le_right w.qp.le (one_le_pow₀ (n := 148) w.bone)
  have he := (hi.trans w.packed).trans
    (le_mul_of_one_le_right w.mp.le (show 1 ≤ N by linarith [w.mn,w.hm]))
  have hq : Q*(B^4)^37 < p := by
    rw [← pow_mul]
    exact w.packed.trans_lt w.grid_large
  have hc : Cover M N S (B^4) Q := by
    refine ⟨w.mp,w.np,w.sp,w.threshold.one,?_,?_⟩
    · have ha : 4 ≤ B := by linarith [w.big,w.sb]
      refine le_trans (mul_le_mul ha w.sb w.sp.le w.bp.le) ?_
      rw [← sq]
      exact pow_le_pow_right₀ w.bone (by decide)
    linarith [w.spaced,w.mn,mul_pos w.qp w.sp]
  exact ⟨w.toModulus,w.bp,w.bm.trans w.mn,w.q,he,hq,fun _ => w.fitting,w.large_window,hc⟩

theorem aspect : Aspect p M N S C D :=
  ⟨⟨w.mp,w.np,w.hs,w.toModulus.hc,w.upper⟩,w.lower,w.mn,w.big.trans w.sd,
    w.sd,w.cs.trans w.sd,w.long⟩

theorem lengths : S^128 ≤ (⌊M/S^3⌋₊:ℝ) ∧ ⌊M/S^3⌋₊ ≤ ⌊M/400⌋₊ ∧
    ⌊M/S^3⌋₊*(2*(S/N)) ≤ 1/16 := by
  have hs := w.sp
  have hn := w.np
  have hm := w.mp
  have hu := Nat.floor_le (show 0 ≤ M/S^3 by positivity)
  have hi : 400 ≤ S^3 := by linarith [w.big,le_self_pow₀ w.hs (by decide : 3 ≠ 0)]
  refine ⟨?_,Nat.floor_mono (div_le_div_of_nonneg_left hm.le (by norm_num) hi),?_⟩
  · have hl : 2*S^131 ≤ M := by
      have hh := mul_le_mul_of_nonneg_right (show 2 ≤ S by linarith [w.big])
        (show 0 ≤ S^131 by positivity)
      rw [← pow_succ'] at hh
      exact hh.trans ((pow_le_pow_right₀ w.hs (by decide : 131+1 ≤ 512)).trans
        (w.d.trans ((le_self_pow₀ (w.hs.trans w.sd) (by decide : 1568 ≠ 0)).trans w.long)))
    have hh := w.aspect.shifts
    apply le_of_mul_le_mul_left _ (show 0 < 2*S^3 by positivity)
    exact le_trans (le_of_eq (by ring : _ = 2*S^131)) (hl.trans hh)
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  have hi' : 32 ≤ S^2 := by linarith [w.big,le_self_pow₀ w.hs (by decide : 2 ≠ 0)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hi' hn.le,w.mn]

theorem interval : M ≤ 2*(⌊M/S^3⌋₊:ℝ)*⌊M/400⌋₊ ∧
    32*(2*(⌊M/S^3⌋₊:ℝ)*⌊M/400⌋₊) ≤ p := by
  have hm := w.mp
  have hs := w.sp
  have hu := Nat.floor_le (show 0 ≤ M/S^3 by positivity)
  obtain ⟨_,_,hl,ht⟩ := periods_exist w.aspect.large
  constructor
  · have he := (le_self_pow₀ w.hs (by decide : 128 ≠ 0)).trans w.lengths.1
    have hi := mul_le_mul_of_nonneg_right (show 400 ≤ (⌊M/S^3⌋₊:ℝ) by linarith [w.big])
      (Nat.cast_nonneg ⌊M/400⌋₊ : (0:ℝ) ≤ _)
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) ht (by positivity)
    (by positivity)) (by norm_num)) ?_
  have hh : M*M ≤ S^3*p := (mul_le_mul_of_nonneg_left w.mn hm.le).trans
    (w.lower.trans (mul_le_mul_of_nonneg_right (w.cs.trans
      (le_self_pow₀ w.hs (by decide))) (by positivity)))
  field_simp
  linarith [mul_self_nonneg M]
end Growth

end Products

end
end
end Complements
