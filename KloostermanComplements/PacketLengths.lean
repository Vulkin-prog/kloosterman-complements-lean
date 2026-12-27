module

public import KloostermanComplements.MeanEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fitting the moving windows and the narrow packet windows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p R T h : ℕ} {M N S C D B Z Q : ℝ} {k : ℕ} {q : ℤ}

structure Growth (p : ℕ) (M N S C D B Q : ℝ) : Prop
    extends Modulus p M N C S where
  many : 10*C ≤ S
  big : 10^10 ≤ S
  d : S^512 ≤ D
  q : 1 ≤ Q
  b : S^4 ≤ B
  long : D^1568 ≤ M
  room : Q*B^340 ≤ M

namespace Growth
variable (w : Growth p M N S C D B Q)
include w

theorem cp : 0 < C := zero_lt_one.trans_le w.toModulus.hc
theorem hs : 1 ≤ S := w.scale.one
theorem sp : 0 < S := zero_lt_one.trans_le w.hs
theorem mp : 0 < M := by linarith [w.hm]
theorem np : 0 < N := w.mp.trans_le w.mn
theorem qp : 0 < Q := zero_lt_one.trans_le w.q
theorem sd : S ≤ D := (le_self_pow₀ w.hs (by decide : 512 ≠ 0)).trans w.d
theorem sb : S ≤ B := (le_self_pow₀ w.hs (by decide : 4 ≠ 0)).trans w.b
theorem cs : C ≤ S := by linarith [w.many,w.cp]
theorem bp : 0 < B := w.sp.trans_le w.sb
theorem bone : 1 ≤ B := w.hs.trans w.sb

theorem packed : Q*B^148 ≤ M :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.bone (by decide : 148 ≤ 340)) w.qp.le).trans w.room

theorem bm : B ≤ M :=
  (le_self_pow₀ w.bone (by decide : 148 ≠ 0)).trans
    ((le_mul_of_one_le_left (by have := w.bp;positivity) w.q).trans w.packed)

theorem spaced : 32*Q*S ≤ M := by
  have hh : 32 ≤ B := by linarith [w.big,w.sb]
  have hi := (mul_le_mul hh w.sb w.sp.le w.bp.le).trans
    ((le_of_eq (sq B).symm).trans (pow_le_pow_right₀ w.bone (by decide : 2 ≤ 148)))
  exact le_trans (le_of_eq (by ring : _ = Q*(32*S)))
    ((mul_le_mul_of_nonneg_left hi w.qp.le).trans w.packed)

theorem grid_large : M < p := by
  have he : C < N := by linarith [w.many,w.cp,w.sb,w.bm,w.mn]
  exact lt_of_mul_lt_mul_left ((show C*M < M*N from
    (mul_comm C M).trans_lt (mul_lt_mul_of_pos_left he w.mp)).trans_le w.lower) w.cp.le

theorem threshold : Threshold 32 (B^4) := by
  have he : (10^10:ℝ)^4 ≤ B :=
    (pow_le_pow_left₀ (by norm_num) w.big 4).trans w.b
  have hi := pow_le_pow_left₀ (by norm_num) he 4
  exact ⟨by norm_num,le_trans (by norm_num) hi,le_trans (by norm_num) hi,
    le_trans (by norm_num) hi,le_trans (by norm_num) hi⟩

theorem large_window : Width p (S/N) := by
  have hm := w.mp
  have hn := w.np
  refine ⟨?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    have hi : C*N ≤ M*N :=
      mul_le_mul_of_nonneg_right (w.cs.trans (w.sb.trans w.bm)) hn.le
    have hu := mul_le_mul_of_nonneg_right w.many (Nat.cast_nonneg p)
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ M by linarith [w.hm]) hn.le
    have ht := mul_le_mul_of_nonneg_right w.toModulus.hc (Nat.cast_nonneg p)
    linarith [w.lower]
  rw [div_le_iff₀ hn]
  linarith [w.spaced,le_mul_of_one_le_left w.sp.le w.q,w.mn,w.sp]

theorem packet_window (hq : 0 < q) (hu : (q:ℝ) ≤ Q) :
    Width p (packetRadius M N S q) := by
  have hm := w.mp
  have hn := w.np
  have hs := w.sp
  have ht : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold packetRadius
  refine ⟨?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hi : 10*C ≤ 4*q*S := by nlinarith [w.many]
    linarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg p),w.lower]
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hu hs.le
  linarith [w.spaced,show M ≤ M*N from le_mul_of_one_le_right hm.le (by linarith [w.hm,w.mn])]

end Growth

end Products

end
end
end Complements
