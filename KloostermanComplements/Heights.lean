module

public import KloostermanComplements.RationalForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Clearing denominators and comparing the four directions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

def low (H : ℝ) (q : ℚ) := |(q.num:ℝ)| ≤ H ∧ (q.den:ℝ) ≤ H

def clear (v : ℚ × ℚ) : Form :=
  ⟨(v.1.num*v.2.den,v.2.num*v.1.den),v.1.den*v.2.den,mul_pos v.1.den_pos v.2.den_pos⟩

variable {H : ℝ} {a b : ℚ × ℚ} {p : ℕ}

theorem clear_bounds (ha : low H a.1) (hb : low H a.2) :
    size (clear a).num ≤ H^2 ∧ ((clear a).den:ℝ) ≤ H^2 := by
  have hh := (abs_nonneg _).trans ha.1
  simp only [clear,size,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,abs_mul,
    Nat.abs_cast,sq]
  exact ⟨max_le (mul_le_mul ha.1 hb.2 (by positivity) hh)
    (mul_le_mul hb.1 ha.2 (by positivity) hh),
    mul_le_mul ha.2 hb.2 (by positivity) hh⟩

theorem clear_value (a : ℚ × ℚ) (v : Point) :
    (clear a).value v = a.1*v.1 + a.2*v.2 := by
  have hd := a.1.den_pos
  have he := a.2.den_pos
  calc
    _ = ((a.1.num:ℚ)/a.1.den)*v.1 + ((a.2.num:ℚ)/a.2.den)*v.2 := by
      unfold Form.value clear dot
      push_cast
      field_simp
    _ = _ := by rw [Rat.num_div_den,Rat.num_div_den]

theorem clear_det (h : det a b ≠ 0) : det (clear a).num (clear b).num ≠ 0 := by
  have ha := a.1.den_pos
  have hb := a.2.den_pos
  have hc := b.1.den_pos
  have hd := b.2.den_pos
  have he : det a b = ((det (clear a).num (clear b).num:ℤ):ℚ) /
      ((clear a).den * ((clear b).den:ℚ)) := by
    calc
      _ = ((a.1.num:ℚ)/a.1.den)*((b.2.num:ℚ)/b.2.den) -
          ((a.2.num:ℚ)/a.2.den)*((b.1.num:ℚ)/b.1.den) := by
        simp only [Rat.num_div_den,det]
      _ = _ := by
        simp only [clear,det,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Nat.cast_mul]
        field_simp
  exact fun H => h (by rw [he,H,Int.cast_zero,zero_div])

theorem scaled_det {u v : Form} (h : det u.num v.num ≠ 0) {j : ℕ} (hj : 0 < j) :
    det (u.scaled j).num (v.scaled j).num ≠ 0 := by
  have hn : (j:ℤ) ≠ 0 := by positivity
  simp only [Form.scaled,det_multiple,det_swap (u.num) ((j:ℤ) • v.num)]
  rw [det_swap v.num u.num]
  exact mul_ne_zero hn (neg_ne_zero.mpr (mul_ne_zero hn (neg_ne_zero.mpr h)))

theorem small_red [NeZero p] {x : ℤ} (h : |(x:ℝ)| < p) (hx : x ≠ 0) :
    (x:ZMod p) ≠ 0 := by
  intro he
  have hl : |x| < (p:ℤ) := by exact_mod_cast h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hh := abs_lt.mp hl
  exact hx (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem row_red [Fact p.Prime] {u v : Form}
    (hu : (u.den:ZMod p) ≠ 0) (hv : (v.den:ZMod p) ≠ 0)
    (h : det u.num v.num ≠ 0) (hl : |((det u.num v.num:ℤ):ℝ)| < p) :
    det (u.row p) (v.row p) ≠ 0 := by
  rw [Form.row,Form.row,det_multiple,det_swap,det_multiple,det_swap,red_det]
  have hn := small_red hl h
  exact mul_ne_zero (inv_ne_zero hu)
    (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hv) (neg_ne_zero.mpr hn)))

end Columns

end Plane

end
end
end Complements
