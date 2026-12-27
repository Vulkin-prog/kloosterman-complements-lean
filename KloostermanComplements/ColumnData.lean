module

public import KloostermanComplements.ContentScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The support and heights for rational linear forms in the column lemma -/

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

structure Heights (Q : Quad p) (H : ℝ) : Prop where
  nums : ∀ i, size (Q.nums i) ≤ H^2
  dens : ∀ i, ((Q.a i).den:ℝ) ≤ H^2
  det_ne : ∀ i j, i ≠ j → det (Q.nums i) (Q.nums j) ≠ 0

theorem Heights.proper {Q : Quad p} (hq : Heights Q H) (b : Tier Y H U h d)
    (hp : Y/H ≤ p) : (Q.multiple h).Proper (H^3) := by
  refine ⟨?_,?_,?_,b.prime_size hp,one_le_pow₀ b.hone⟩
  · intro i
    change size ((h:ℤ) • Q.nums i) ≤ _
    rw [size_multiple]
    exact (mul_le_mul b.hsmall (hq.nums i) (size_nonneg _) b.hpos.le).trans_eq (by ring)
  · intro i
    exact (hq.dens i).trans (pow_le_pow_right₀ b.hone (by decide))
  · intro i j hij
    exact scaled_det (hq.det_ne _ _ hij) (by exact_mod_cast b.hpositive)

structure Forms (p : ℕ) where
  l : Fin 4 → ℚ × ℚ
  f : Fin 4 → ZMod p → ℂ
  unit : ∀ i x, ‖f i x‖ ≤ 1

namespace Forms
variable (G : Forms p)

def quad : Quad p := ⟨fun i => clear (G.l i),G.f,G.unit⟩

def axes (H : ℝ) :=
  (∀ i, low H (G.l i).1 ∧ low H (G.l i).2) ∧
  ∀ i j, i ≠ j → det (G.l i) (G.l j) ≠ 0

theorem heights (hl : G.axes H) : Heights G.quad H :=
  ⟨fun i => (clear_bounds (a := G.l i) (hl.1 i).1 (hl.1 i).2).1,
   fun i => (clear_bounds (a := G.l i) (hl.1 i).1 (hl.1 i).2).2,
   fun i j hij => clear_det (hl.2 i j hij)⟩

def evaluate (i : Fin 4) (v : Point) :=
  (G.l i).1*v.1 + (G.l i).2*v.2

end Forms

/-- Zero outside the open interval of integer representatives, including at a
nonintegral value. -/
def readCentered (g : ZMod p → ℂ) (t : ℚ) : ℂ :=
  if h : ∃ z : ℤ, t = z then
    if 2*|h.choose| < (p:ℤ) then g h.choose else 0
  else 0

theorem readCentered_int (g : ZMod p → ℂ) (z : ℤ) :
    readCentered g z = if 2*|z| < (p:ℤ) then g z else 0 := by
  have he : ∃ a : ℤ, (z:ℚ) = a := ⟨z,rfl⟩
  have hh : he.choose = z := by exact_mod_cast he.choose_spec.symm
  rw [readCentered,dite_eq_left he,hh]

theorem Forms.eval_eq (G : Forms p) (v : Point) :
    G.quad.weight v = ∏ i, readCentered (G.f i) (G.evaluate i v) := by
  unfold Quad.weight factor
  refine prod_congr rfl fun i _ => ?_
  rw [Forms.evaluate,← clear_value]
  by_cases he : ∃ z : ℤ, (clear (G.l i)).value v = z
  · obtain ⟨z,hz⟩ := he
    rw [hz,readCentered_int]
    exact (clear (G.l i)).read_integer (G.f i) hz
  rw [readCentered,dite_eq_right he]
  exact (clear (G.l i)).read_noninteger _ (not_exists.mp he)

theorem det_quotient (hh : h ∈ D.natAbs.divisors) :
    D/(h:ℤ) ≠ 0 ∧ |((D/(h:ℤ):ℤ):ℝ)| ≤ |(D:ℝ)| := by
  obtain ⟨hd,hD⟩ := Nat.mem_divisors.mp hh
  have hp := Nat.pos_of_mem_divisors hh
  have he := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr hd)
  refine ⟨by intro h;rw [h,mul_zero] at he;omega,?_⟩
  have ht := congrArg (fun z : ℤ => |(z:ℝ)|) he
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at ht
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hp : (1:ℝ) ≤ h)).trans_eq ht

end Columns

end Plane

end
end
end Complements
