module

public import KloostermanComplements.PrimeCorrection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the real phase from the two coprime periods -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d : ℕ} {a b k D : ℤ}

theorem additive_add (u v : ℝ) :
    additive (u + v) = additive u * additive v := by
  rw [additive,additive,additive,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem additive_iff_char [NeZero d] (z : ℤ) :
    ZMod.stdAddChar (z:ZMod d) = additive ((z:ℝ)/d) := by
  rw [ZMod.stdAddChar_coe,additive]
  push_cast
  congr 1
  ring

theorem additive_norm (u : ℝ) : ‖additive u‖ = 1 := by
  have he : additive u = Complex.exp (((u * (2 * π):ℝ):ℂ) * Complex.I) := by
    rw [additive]
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_ofReal_mul_I]

theorem additive_lip (u v : ℝ) :
    ‖additive u - additive v‖ ≤ 2*π*|u-v| := by
  have he : additive u - additive v = (additive (u-v)-1) * additive v := by
    rw [sub_mul,one_mul,← additive_add,sub_add_cancel]
  have hg : additive (u-v) = Complex.exp (Complex.I * ((2*π*(u-v):ℝ):ℂ)) := by
    rw [additive]
    push_cast
    congr 1
    ring
  rw [he,norm_mul,additive_norm,mul_one,hg]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)])

def common (p d : ℕ) (k : ℤ) (w : Point → Point) (x : Point) :=
  additive ((k:ℝ) / d * (position x x (w x) / p))

theorem common_norm (p d : ℕ) (k : ℤ) (w : Point → Point) (x : Point) :
    ‖common p d k w x‖ = 1 := additive_norm _

theorem split_additive [NeZero p] [NeZero d] (he : a*d + b*p = (1:ℤ))
    (k z : ℤ) (t : ℝ) :
    additive ((k:ℝ)/d * ((t+z)/p)) =
      additive ((k:ℝ)/d * (t/p)) *
      ZMod.stdAddChar (((k*b:ℤ):ZMod d) * (z:ZMod d)) *
      ZMod.stdAddChar (((k*a:ℤ):ZMod p) * (z:ZMod p)) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he' : (a:ℝ)*d + (b:ℝ)*p = 1 := by exact_mod_cast he
  rw [← Int.cast_mul,← Int.cast_mul,additive_iff_char,additive_iff_char,
    ← additive_add,← additive_add]
  congr 1
  push_cast
  field_simp
  linear_combination -(k:ℝ)*z * he'

namespace Frame

variable [Fact p.Prime] [NeZero d] {w : Point → Point} {x : Point}

theorem offset_split (B : Frame p) (hw : Coherent d D w) (hx : primitive (B.apply x))
    (he : a*d + b*p = (1:ℤ)) (k : ℤ) :
    additive ((k:ℝ)/d * ((position x x (w x) + B.offset w x)/p)) =
      common p d k w x *
      ZMod.stdAddChar (((k*b:ℤ):ZMod d) * B.periodicOffset d w (red d x)) *
      B.twist D w (k*a:ℤ) x := by
  rw [split_additive he,common,B.periodic_eq hw hx,B.twist_eq hw hx]

end Frame

end Plane

end
end
end Complements
