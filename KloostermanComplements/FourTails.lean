module

public import KloostermanComplements.RationalPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single denominator for the relation among the four tails -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}

variable {i j k l : ℤ} {t u v w : ℝ} (p : Piece M N Z b i t)
    (q : Piece M N Z b j u) (r : Piece M N Z b k v) (s' : Piece M N Z b l w)

theorem Piece.scale {D : ℤ} (he : D = p.q*q.q*r.q*s'.q) (hz : 12 ≤ Z) (hm : Z^85 ≤ M) :
    Near (D*(t-p.r)) 0 ∧ |D*p.r| ≤ 1/8 := by
  have h1 : 1 ≤ Z := by linarith
  have hz' := zero_lt_one.trans_le h1
  have hm' := zero_lt_one.trans_le ((one_le_pow₀ h1).trans hm)
  rw [he]
  refine ⟨(p.rational.mul (q.q*r.q*s'.q)).change (by push_cast;ring) (by simp),?_⟩
  push_cast
  rw [show (p.q:ℝ)*q.q*r.q*s'.q*p.r = (q.q:ℝ)*r.q*s'.q*(p.q*p.r) by ring,
    abs_mul,abs_of_pos (mul_pos (mul_pos q.qp r.qp) s'.qp)]
  have he' : (q.q:ℝ)*r.q*s'.q ≤ Z^111 :=
    (mul_le_mul (mul_le_mul q.upper r.upper r.qp.le (by positivity))
      s'.upper s'.qp.le (by positivity)).trans_eq (by ring)
  refine (mul_le_mul he' p.tail (abs_nonneg _) (by positivity)).trans ?_
  have hi : 8*Z^158 ≤ M^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
    rw [← pow_mul,show 85*2 = 12+158 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((show 8 ≤ Z by linarith).trans
      (le_self_pow₀ h1 (by decide))) (by positivity)
  field_simp
  linarith

theorem abs_four {a d x y L : ℝ} (ha : |a| ≤ L) (hd : |d| ≤ L)
    (hx : |x| ≤ L) (hy : |y| ≤ L) : |a+d-x-y| ≤ 4*L :=
  ((abs_sub ..).trans (add_le_add
    ((abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ha hd)) hx))
    hy)).trans_eq (by ring)

theorem Piece.four (hz : 12 ≤ Z) (hm : Z^85 ≤ M)
    (h : Near (t+u-v-w) (Z/(M*N))) :
    |p.r+q.r-r.r-s'.r| ≤ Z/(M*N) := by
  let D := p.q*q.q*r.q*s'.q
  have hp : (0:ℝ) < D := by
    dsimp [D]
    push_cast
    exact mul_pos (mul_pos (mul_pos p.qp q.qp) r.qp) s'.qp
  obtain ⟨pa,ha⟩ := p.scale q r s' (D := D) rfl hz hm
  obtain ⟨pd,hd⟩ := q.scale p r s' (D := D) (by unfold D; ring) hz hm
  obtain ⟨px,hx⟩ := r.scale q p s' (D := D) (by unfold D; ring) hz hm
  obtain ⟨py,hy⟩ := s'.scale q r p (D := D) (by unfold D; ring) hz hm
  have hw : Near (D*p.r+D*q.r-D*r.r-D*s'.r) (D*(Z/(M*N))) :=
    ((h.mul D).sub (((pa.add pd).sub px).sub py)).change (by ring) (by rw [abs_of_pos hp];simp)
  have he := hw.small ((abs_four ha hd hx hy).trans (by norm_num))
  rw [← mul_add,← mul_sub,← mul_sub,abs_mul,abs_of_pos hp] at he
  exact le_of_mul_le_mul_left he hp

end Rows

end
end
end Complements
