module

public import KloostermanComplements.GridCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balancing the two terms from the sum over common divisors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

variable [Fact p.Prime] {Q : Quad p}

def reserve (V : ℝ) (J : ℕ) := V^(J+14)

theorem reserve_one (hv : 1 ≤ V) (J : ℕ) : 1 ≤ reserve V J := one_le_pow₀ hv

namespace Tier
variable (b : Tier Y H U h d)
include b

theorem base_le (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y) (hf : Sampling.Arc.fee p ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) :
    (Q.multiple h).base (H*Y/h) ≤ (7*H*Y*V)^2*(1/U^32) := by
  have hh := b.hpos
  have hy := b.ypos
  have hU := b.upos
  have hV := zero_lt_one.trans_le hv
  have hl : 0 ≤ Sampling.Arc.fee p := by
    have hu : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    unfold Sampling.Arc.fee; linarith [Real.log_nonneg hu]
  have he : 3*(H*Y/h)+4*Sampling.Arc.fee p*p ≤ 7*H*Y*V := calc
    _ ≤ 3*(H*Y*V)+4*V*(H*Y) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (b.square_upper.trans
        (le_mul_of_one_le_right (by positivity) hv)) (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) hp (by positivity) (by positivity))
    _ = _ := by ring
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hg (gowersNorm_nonneg 2 _) (sq_nonneg _)

theorem mean_cost (J : ℕ) (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y)
    (hf : Sampling.Arc.fee p ≤ V) (hm : overhead M ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) :
    3*span H h d*d *
    (U^15/h * (d * (overhead M ^ (4+J+8) * (Q.multiple h).base (H*Y/h)))) ≤
      1176 * reserve V J * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have hV := zero_lt_one.trans_le hv
  have hk := zero_lt_one.trans_le b.span_size
  have hm' := zero_lt_one.trans_le (one_le_overhead M)
  have he := b.base_le hv hp hf hg
  have ht := rate_ratio Y b.upos (b.paid 4 10 (by decide))
  calc
    _ ≤ 3*span H h d*d *
        (U^15/h * (d * (V ^ (4+J+8) * ((7*H*Y*V)^2*(1/U^32))))) := by
      gcongr
      exact mul_nonneg (sq_nonneg _) (gowersNorm_nonneg 2 _)
    _ = 1176 * reserve V J * (H^4*d*Y^2/U^(10+7)) := by
      unfold span reserve
      rw [show 4+J+8=J+12 by omega,pow_add V J 12,pow_add V J 14]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by unfold reserve;positivity)

theorem tail_cost :
    3*span H h d*d * (18*(H*Y/h)^2/(U^15/h)) ≤ 432 * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have ht : H^4 ≤ U^8 := (pow_le_pow_left₀ hH.le b.cap 4).trans_eq (by ring)
  calc
    _ = 432 * (H^4*Y^2/U^(8+7)) := by unfold span;field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ratio Y b.upos ht) (by norm_num)

theorem main_cost (J : ℕ) (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y)
    (hf : Sampling.Arc.fee p ≤ V) (hm : overhead M ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) :
    3*span H h d*d * budget (Q.multiple h) (H*Y/h) (U^15/h) M (4+J) d ≤
      (1176*reserve V J + 432) * rate Y U := by
  rw [budget,mul_add,add_mul]
  exact add_le_add (b.mean_cost J hv hp hf hm hg) b.tail_cost

end Tier

end Columns

end Plane

end
end
end Complements
