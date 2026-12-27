module

public import KloostermanComplements.ColumnScales
public import KloostermanComplements.FullColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform parameters for every content and modulus -/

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

structure Tier (Y H U : ℝ) (h d : ℕ) : Prop extends Scales Y H U where
  hsmall : (h:ℝ) ≤ H
  dsmall : (d:ℝ) ≤ H
  first : 1 ≤ (h:ℝ)
  modulus : 1 ≤ (d:ℝ)

def span (H : ℝ) (h d : ℕ) := 8*h*H^2/d
def separation (Y H : ℝ) (h : ℕ) := Y/(2*H)/h
def labels (H U : ℝ) (T d : ℕ) := 16*T*H^3/(d*U^32)
def radius (H U Y : ℝ) := 8*H^3*Y/U^64
def limit (Y : ℝ) := ⌈Y^12⌉₊

namespace Scales
variable (a : Scales Y H U)
include a

theorem order : (⌈U^192⌉₊:ℝ) ≤ Y := calc
  _ ≤ 2*U^192 := a.sample_max
  _ ≤ U^2 * U^192 := mul_le_mul_of_nonneg_right a.floor_U (by positivity)
  _ = U^194 := by ring
  _ ≤ _ := a.le_y (by decide)

theorem split_point : 1 ≤ Y/U^32 :=
  (one_le_div (by have := a.upos;positivity)).mpr (a.le_y (by decide))

theorem prime_size (hp : Y/H ≤ p) : 2*H^3*H^3 < (p:ℝ) := by
  apply lt_of_lt_of_le _ hp
  rw [lt_div_iff₀ a.hpos]
  calc
    _ = 2*H^7 := by ring
    _ < H^2*H^7 := by
      exact mul_lt_mul_of_pos_right (by nlinarith [a.lower]) (by have := a.hpos;positivity)
    _ = H^9 := by ring
    _ ≤ _ := a.le_hy (by decide)

end Scales

namespace Tier
variable (b : Tier Y H U h d)
include b

theorem hpositive : (0:ℝ) < h := zero_lt_one.trans_le b.first
theorem dpositive : (0:ℝ) < d := zero_lt_one.trans_le b.modulus

theorem square_lower : 1 ≤ H*Y/h := (one_le_div b.hpositive).mpr
  (b.hsmall.trans (le_mul_of_one_le_right b.hpos.le b.base))

theorem square_upper : H*Y/h ≤ H*Y :=
  div_le_self (mul_nonneg b.hpos.le b.ypos.le) b.first

theorem square_fits : H*Y/h ≤ 2*(Y^(rho 4/16)*Y) := by
  have hh : H ≤ Y^(rho 4/16) := le_trans (by nlinarith [b.lower]) b.column_room
  exact b.square_upper.trans ((mul_le_mul_of_nonneg_right hh b.ypos.le).trans
    (le_mul_of_one_le_left (mul_nonneg (b.hpos.le.trans hh) b.ypos.le) (by norm_num)))

theorem separation_pos : 0 < separation Y H h :=
  div_pos (div_pos b.ypos (mul_pos (by norm_num) b.hpos)) b.hpositive

theorem separated_enough : Y/Y^(rho 4/16) ≤ separation Y H h := by
  rw [separation,div_div]
  have hh := b.hpos
  have hp := b.hpositive
  exact div_le_div_of_nonneg_left b.ypos.le (by positivity)
    ((mul_le_mul_of_nonneg_left b.hsmall (by positivity : 0 ≤ 2*H)).trans b.column_room)

theorem span_size : 1 ≤ span H h d := by
  rw [span,one_le_div b.dpositive]
  have hh := b.hpos
  have hi := b.first
  have hd : (d:ℝ) ≤ H^2 := b.dsmall.trans (le_self_pow₀ b.hone (by decide))
  exact hd.trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem covers : 2*(H*Y)/(separation Y H h)/d ≤ span H h d-2 := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.hpositive
  have hy := b.ypos
  have he : 2*(H*Y)/(separation Y H h)/d = 4*h*H^2/d := by
    unfold separation
    field_simp
    ring
  have ht : (d:ℝ) ≤ H^2 := b.dsmall.trans (le_self_pow₀ b.hone (by decide))
  have hl := le_mul_of_one_le_left (sq_nonneg H) b.first
  rw [he,span,le_sub_iff_add_le,show 4*(h:ℝ)*H^2/d+2 = (4*(h:ℝ)*H^2+2*d)/d by field_simp,div_le_div_iff_of_pos_right hd]
  linarith

theorem enough_labels (ht : U^192 ≤ (T:ℝ)) : 1 ≤ labels H U T d := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.upos
  rw [labels,one_le_div (by positivity)]
  have he : U^32 ≤ (T:ℝ) := (pow_le_pow_right₀ b.one (by decide : 32 ≤ (192:ℕ))).trans ht
  have hD : (d:ℝ) ≤ H^3 := b.dsmall.trans (le_self_pow₀ b.hone (by decide))
  rw [mul_comm (d:ℝ)]
  exact mul_le_mul (he.trans (by linarith [Nat.cast_nonneg (α := ℝ) T]))
    hD hd.le (by positivity)

theorem labels_fit (T : ℕ) :
    2*T*radius H U Y = labels H U T d*d*(Y/U^32) := by
  have hd := b.dpositive
  have hp := b.upos
  unfold radius labels
  field_simp
  ring

theorem band_width (hD : |(D:ℝ)| ≤ H) :
    width H (separation Y H h) (1/U^64) (H*Y/h) D d ≤ radius H U Y := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.hpositive
  have hy := b.ypos
  have hu := b.upos
  have ht : (h:ℝ)/Y ≤ Y/U^64 :=
    (div_le_one hy |>.mpr (b.hsmall.trans b.hle)).trans
      ((one_le_div (by positivity)).mpr (b.le_y (by decide)))
  have he : 2*H*|(D:ℝ)|/separation Y H h ≤ 4*H^3*(Y/U^64) := calc
    _ ≤ 2*H*H/separation Y H h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) b.separation_pos.le
    _ = 4*H^3*(h/Y) := by unfold separation;field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have he' : d*(1/U^64)*(2*H*(H*Y/h)) ≤ 2*H^3*(Y/U^64) := calc
    _ ≤ H*(1/U^64)*(2*H*(H*Y)) := by gcongr; exact b.dsmall; exact b.square_upper
    _ = _ := by ring
  exact (add_le_add he he').trans (by rw [radius,mul_div_assoc];linarith [show 0 ≤ H^3*(Y/U^64) by positivity])

theorem projected_height : h+d*(span H h d+1) ≤ Y^7 := by
  have hh := b.hpos
  have hd := b.dpositive
  have hy := b.ypos
  have ht := le_self_pow₀ (n := 3) b.hone (by decide)
  have he : (h:ℝ)*H^2 ≤ H^3 := (mul_le_mul_of_nonneg_right b.hsmall
    (sq_nonneg _)).trans_eq (by ring)
  calc
    _ = h + 8*((h:ℝ)*H^2)+d := by unfold span;field_simp;ring
    _ ≤ 10*H^3 := by linarith [b.hsmall,b.dsmall]
    _ ≤ Y^4*Y^3 := by
      have hk : (10:ℝ) ≤ Y^4 := (by norm_num : (10:ℝ) ≤ 2^4).trans
        (pow_le_pow_left₀ (by norm_num) b.two _)
      gcongr; exact b.hle
    _ = _ := by ring

theorem face_height : Face.height (H*Y/h) H (span H h d) h d ⌈U^192⌉₊ ≤ limit Y := by
  have hh := b.hpos
  have hd := b.dpositive
  have hp := b.hpositive
  have hy := b.ypos
  have hh' := b.hle
  have hk := b.span_size
  have hK : 0 ≤ span H h d := by linarith
  calc
    _ ≤ Y*Y^7*(Y*Y*(Y*Y)) := by
      unfold Face.height
      exact mul_le_mul (mul_le_mul b.order b.projected_height (by positivity) hy.le)
        (mul_le_mul (mul_le_mul b.two hh' hh.le hy.le) (b.square_upper.trans
          (mul_le_mul_of_nonneg_right hh' hy.le)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = Y^12 := by ring
    _ ≤ _ := Nat.le_ceil _

theorem support_height : 4*H^3*(H*Y/h) ≤ limit Y := by
  have hh := b.hpos
  have hp := b.hpositive
  have hy := b.ypos
  calc
    _ ≤ Y^2*Y^3*(Y*Y) := by
      have hk : (4:ℝ) ≤ Y^2 := by nlinarith [b.two]
      have ht := b.square_upper.trans (mul_le_mul_of_nonneg_right b.hle hy.le)
      gcongr;exact b.hle
    _ = Y^7 := by ring
    _ ≤ Y^12 := pow_le_pow_right₀ b.base (by decide)
    _ ≤ _ := Nat.le_ceil _

end Tier

end Columns

end Plane

end
end
end Complements
