module

public import KloostermanComplements.PhaseSplit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact formula for the discarded part of the real position -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d : ℕ} {D : ℤ} {T J : ℝ} {w : Point → Point} {x l : Point}

structure Observed (T : ℝ) (l v : Point) : Prop where
  nonzero : l ≠ 0
  large : T ≤ size v
  away : size l * T ≤ |((dot l v:ℤ):ℝ)|

theorem Observed.nonvanish {v : Point} (h : Observed T l v) (ht : 0 < T) :
    dot l v ≠ 0 := by
  have he := (mul_pos (size_pos h.nonzero) ht).trans_le h.away
  exact Int.cast_ne_zero.mp (abs_pos.mp he)

theorem observe_self (ht : 0 < T) (hx : T ≤ size x) : Observed T x x := by
  have h : x ≠ 0 := by rintro rfl; simp [size] at hx; linarith
  refine ⟨h,hx,?_⟩
  exact (mul_le_mul_of_nonneg_left hx (size_nonneg x)).trans
    ((sq (size x)).symm.le.trans ((size_sq_le x).trans (le_abs_self _)))

theorem observe_first (h : T ≤ |(x.1:ℝ)|) : Observed T (1,0) x :=
  ⟨by simp,h.trans (size_fst x),by simpa [size,dot]⟩

theorem observe_second (h : T ≤ |(x.2:ℝ)|) : Observed T (0,1) x :=
  ⟨by simp,h.trans (size_snd x),by simpa [size,dot]⟩

namespace Frame
variable (B : Frame p)

theorem offset_dot (hw : Coherent d D w) (hx : primitive (B.apply x)) (l : Point) :
    (p:ℤ) * dot l (w (B.apply x)) =
    dot (B.pull l) (w x) + B.offset w x * dot l (B.apply x) := by
  rw [B.dot_pull,← shift_eval,← B.offset_eq hw hx]
  simp [dot]
  ring

theorem offset_minor (hw : Coherent d D w) (hx : primitive (B.apply x)) (l : Point) :
    dot x x * ((p:ℤ) * dot l (w (B.apply x)) - B.offset w x * dot l (B.apply x)) -
      dot x (w x) * dot l (B.apply x) = det x (B.pull l) * D := by
  rw [B.offset_dot hw hx,add_sub_cancel_right,← B.dot_pull,minor,
    hw.det_eq _ (B.primitive_of_apply hx)]

def delta (l : Point) (w : Point → Point) (x : Point) :=
  position l (B.apply x) (w (B.apply x)) -
    (position x x (w x) + B.offset w x) / p

theorem offset_delta [NeZero p] (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hl : dot l (B.apply x) ≠ 0) :
    B.delta l w x * (p * ((dot x x:ℤ):ℝ) * (dot l (B.apply x):ℤ)) =
      (det x (B.pull l):ℤ) * (D:ℝ) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hl' : ((dot l (B.apply x):ℤ):ℝ) ≠ 0 := by exact_mod_cast hl
  have hx' : ((dot x x:ℤ):ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (dot_self_pos (B.primitive_of_apply hx)).ne'
  have he := congrArg (Int.cast (R := ℝ)) (B.offset_minor hw hx l)
  push_cast at he
  rw [delta,position,position]
  field_simp
  linear_combination he

theorem row_loss [NeZero p] {M : ℝ} (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hf : B.Fits M) (ho : Observed T l (B.apply x)) (ht : 0 < T) :
    |B.delta l w x| * p * size x * T ≤ 4*M*|(D:ℝ)| := by
  have hn := size_pos (B.primitive_of_apply hx).nonzero
  have hm := size_pos ho.nonzero
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hq : size x ^ 2 ≤ |((dot x x:ℤ):ℝ)| := (size_sq_le _).trans (le_abs_self _)
  have he := congrArg abs (B.offset_delta hw hx (ho.nonvanish ht))
  simp only [abs_mul,abs_of_pos hp] at he
  apply le_of_mul_le_mul_right _ (mul_pos hn hm)
  calc
    _ = |B.delta l w x| * (p * size x ^ 2 * (size l * T)) := by ring
    _ ≤ |B.delta l w x| * (p * |((dot x x:ℤ):ℝ)| * |((dot l (B.apply x):ℤ):ℝ)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hq hp.le)
        ho.away (by positivity) (by positivity)) (abs_nonneg _)
    _ = _ := he
    _ ≤ (2*size x*(2*size l*M))*|(D:ℝ)| :=
      mul_le_mul_of_nonneg_right (det_bound le_rfl (hf.pull le_rfl)) (abs_nonneg _)
    _ = _ := by ring

theorem position_loss [NeZero p] (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hf : B.Fits (2*J*√p)) (ho : Observed T l (B.apply x)) (ht : 0 < T) :
    |B.delta l w x| ≤ 32*J^2*|(D:ℝ)|/T^2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hv := ho.large.trans (hf.image (u := x) le_rfl)
  let M := 2*J*√p
  have hm : 0 ≤ M := hf.nonneg
  have he : M^2 = 4*J^2*p := by
    unfold M
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
    ring
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (|B.delta l w x| * p * T)*T := by ring
    _ ≤ (|B.delta l w x| * p * T)*(2*M*size x) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = |B.delta l w x| * p * size x * T * (2*M) := by ring
    _ ≤ 4*M*|(D:ℝ)| * (2*M) :=
      mul_le_mul_of_nonneg_right (B.row_loss hw hx hf ho ht) (by positivity)
    _ = 8*M^2*|(D:ℝ)| := by ring
    _ = _ := by rw [he]; ring

theorem phase_loss [Fact p.Prime] [NeZero d] {a b : ℤ} (he : a*d + b*p = (1:ℤ))
    (hw : Coherent d D w) (hx : primitive (B.apply x))
    (hf : B.Fits (2*J*√p)) (ho : Observed T l (B.apply x)) (ht : 0 < T) (k : ℤ) :
    ‖liftPhase k d l (B.apply x) (w (B.apply x)) -
      common p d k w x *
      ZMod.stdAddChar (((k*b:ℤ):ZMod d) * B.periodicOffset d w (red d x)) *
      B.twist D w (k*a:ℤ) x‖ ≤ 64*π*|((k*D:ℤ):ℝ)| * J^2/T^2 := by
  rw [← B.offset_split hw hx he,liftPhase,Int.cast_natCast]
  refine (additive_lip _ _).trans ?_
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  rw [← mul_sub,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_self (abs_nonneg _) hd) (B.position_loss hw hx hf ho ht)
    (abs_nonneg _) (abs_nonneg _)) (by positivity : 0 ≤ 2*π)).trans_eq ?_
  rw [Int.cast_mul,abs_mul]
  ring

end Frame

end Plane

end
end
end Complements
