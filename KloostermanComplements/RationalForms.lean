module

public import KloostermanComplements.PlaneRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral tests for rational forms and their centered representatives -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

structure Form where
  num : Point
  den : ℕ
  positive : 0 < den

namespace Form

variable {p h : ℕ} (a : Form)

def value (x : Point) : ℚ := ((dot a.num x:ℤ):ℚ)/a.den

def scaled (h : ℕ) : Form := ⟨(h:ℤ) • a.num,a.den,a.positive⟩

def row (p : ℕ) [Fact p.Prime] := (a.den:ZMod p)⁻¹ • red p a.num

def whole (x : Point) := (a.den:ℤ) ∣ dot a.num x
def centered (p : ℕ) (x : Point) := 2*|dot a.num x| < (p:ℤ)*a.den

def read (g : ZMod p → ℂ) (z : ℤ) :=
  if (a.den:ℤ) ∣ z ∧ 2*|z| < (p:ℤ)*a.den then g ((z/(a.den:ℤ):ℤ):ZMod p) else 0

theorem read_bound {g : ZMod p → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1) (x : ℤ) :
    ‖a.read g x‖ ≤ 1 := by unfold read; split; exact hg _; simp

theorem read_support {g : ZMod p → ℂ} {x : Point}
    (h : a.read g (dot a.num x) ≠ 0) : a.whole x ∧ a.centered p x := by
  by_contra he
  exact h (ite_eq_right he)

theorem read_scale (h : ℕ) (g : ZMod p → ℂ) (x : Point) :
    (a.scaled h).read g (dot (a.scaled h).num x) =
      a.read g (dot a.num ((h:ℤ) • x)) := by
  have he : dot (a.scaled h).num x = dot a.num ((h:ℤ) • x) := by
    simp [scaled,dot]
    ring
  rw [he]
  rfl

theorem read_integer (g : ZMod p → ℂ) {x : Point} {z : ℤ} (hz : a.value x = z) :
    a.read g (dot a.num x) = if 2*|z| < (p:ℤ) then g z else 0 := by
  have hd := a.positive
  have hd' : (0:ℤ) < a.den := by exact_mod_cast hd
  have he : dot a.num x = z*(a.den:ℤ) := by
    exact_mod_cast (div_eq_iff (by positivity : (a.den:ℚ) ≠ 0)).mp hz
  rw [read,he]
  simp [abs_mul,abs_of_pos hd',← mul_assoc,Int.mul_ediv_cancel _ hd'.ne',
    mul_lt_mul_iff_left₀ hd']

theorem read_noninteger (g : ZMod p → ℂ) {x : Point}
    (h : ∀ z : ℤ, a.value x ≠ z) : a.read g (dot a.num x) = 0 := by
  have hd := a.positive
  have hn : ¬ a.whole x := by
    rintro ⟨z,hz⟩
    exact h z ((div_eq_iff (by positivity : (a.den:ℚ) ≠ 0)).mpr
      (by rw [hz]; push_cast; ring))
  exact ite_eq_right (fun he => hn he.1)

theorem read_mod [Fact p.Prime] (hd : (a.den:ZMod p) ≠ 0) (g : ZMod p → ℂ)
    {x : Point} (hx : a.whole x) (hc : a.centered p x) :
    a.read g (dot a.num x) = g (dot (a.row p) (red p x)) := by
  have he : dot (a.row p) (red p x) = (a.den:ZMod p)⁻¹ * ((dot a.num x:ℤ):ZMod p) := by
    rw [← red_dot]
    simp [row,dot]; ring
  rw [read,ite_eq_left ⟨hx,hc⟩,he]
  congr 1
  apply mul_left_cancel₀ hd
  rw [mul_inv_cancel_left₀ hd]
  rw [← Int.cast_natCast,← Int.cast_mul,Int.mul_ediv_cancel' hx]

end Form

end Columns

end Plane

end
end
end Complements
