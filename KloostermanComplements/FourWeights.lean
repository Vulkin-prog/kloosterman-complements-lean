module

public import KloostermanComplements.Heights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four rational forms after taking the content of a column -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

structure Quad (p : ℕ) where
  a : Fin 4 → Form
  f : Fin 4 → ZMod p → ℂ
  unit : ∀ i x, ‖f i x‖ ≤ 1

variable {p : ℕ}

namespace Quad
variable (Q : Quad p) {R : ℝ}

def nums (i : Fin 4) := (Q.a i).num
def weights (i : Fin 4) := (Q.a i).read (Q.f i)
def weight (x : Point) := factor Q.nums Q.weights x

def multiple (h : ℕ) : Quad p := ⟨fun i => (Q.a i).scaled h,Q.f,Q.unit⟩

theorem small : Plane.small Q.weights := fun i z => (Q.a i).read_bound (Q.unit i) z

theorem bound (x : Point) : ‖Q.weight x‖ ≤ 1 := Q.small.factor_bound _ _

theorem multiple_eq (h : ℕ) (x : Point) :
    (Q.multiple h).weight x = Q.weight ((h:ℤ) • x) := by
  unfold weight factor
  refine prod_congr rfl fun i _ => ?_
  exact (Q.a i).read_scale h (Q.f i) x

theorem active (x : Point) (h : Q.weight x ≠ 0) (i : Fin 4) :
    (Q.a i).whole x ∧ (Q.a i).centered p x := by
  apply (Q.a i).read_support (g := Q.f i)
  intro he
  apply h
  unfold weight factor
  exact prod_eq_zero (mem_univ i) he

structure Proper (Q : Quad p) (R : ℝ) : Prop where
  numerators : ∀ i, size (Q.nums i) ≤ R
  denominators : ∀ i, ((Q.a i).den:ℝ) ≤ R
  distinct : ∀ i j, i ≠ j → det (Q.nums i) (Q.nums j) ≠ 0
  size_field : 2*R*R < (p:ℝ)
  large : 1 ≤ R

namespace Proper
variable {Q : Quad p}

theorem nonzero (h : Q.Proper R) (i : Fin 4) : Q.nums i ≠ 0 := by
  intro he
  by_cases hi : i = 0
  · have hn := h.distinct i 1 (by omega)
    simp [he,det] at hn
  · have hn := h.distinct i 0 hi
    simp [he,det] at hn

variable [Fact p.Prime]

theorem den_ne (h : Q.Proper R) (i : Fin 4) : ((Q.a i).den:ZMod p) ≠ 0 := by
  have he : ((Q.a i).den:ℝ) < p := by
    nlinarith [h.denominators i,h.large,h.size_field]
  exact fun hg => he.not_ge (Nat.cast_le.mpr
    (Nat.le_of_dvd (Q.a i).positive ((ZMod.natCast_eq_zero_iff _ _).mp hg)))

theorem independent (h : Q.Proper R) (i j : Fin 4) (hij : i ≠ j) :
    det ((Q.a i).row p) ((Q.a j).row p) ≠ 0 :=
  row_red (h.den_ne i) (h.den_ne j) (h.distinct i j hij)
    ((det_bound (h.numerators i) (h.numerators j)).trans_lt h.size_field)

end Proper

variable [Fact p.Prime]

def fieldWeight (x : Residue p) :=
  product ((Q.a 0).row p) (fun i : Fin 3 => (Q.a i.succ).row p)
    (Q.f 0) (fun i => Q.f i.succ) x

theorem field_eq (h : Q.Proper R) {x : Point}
    (hi : ∀ i, (Q.a i).whole x ∧ (Q.a i).centered p x) :
    Q.weight x = Q.fieldWeight (red p x) := by
  have he (i : Fin 4) : Q.weights i (dot (Q.nums i) x) =
      Q.f i (dot ((Q.a i).row p) (red p x)) :=
    (Q.a i).read_mod (h.den_ne i) _ (hi i).1 (hi i).2
  simp only [weight,factor,he,fieldWeight,product,Fin.prod_univ_succ]

theorem field_tests (h : Q.Proper R) {S : ℝ} (hs : 1 ≤ S) :
    Tests (square S) (fun x => Q.fieldWeight (red p x))
      ((3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 (Q.f 0)) :=
  four_box (u := (Q.a 0).row p) (A := fun i => (Q.a i.succ).row p)
    (g := fun i => Q.f i.succ) hs (fun i => h.independent 0 i.succ (Fin.succ_ne_zero i).symm)
    (h.independent _ _ (by decide)) (fun i => Q.unit i.succ) _

end Quad

end Columns

end Plane

end
end
end Complements
