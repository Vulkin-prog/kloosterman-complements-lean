module

public import KloostermanComplements.FourWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisibility and two strict cuts for each rational argument -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S B R : ℝ} {s : Finset Point} {F : Point → ℂ} {N p : ℕ}

theorem dot_scale_row (u x : Point) (a : ℤ) :
    dot (a • u) x = a * dot u x := by simp [dot];ring

theorem Tests.support (h : Tests s F B) (hs : s ⊆ square S) {a : Form}
    (hu : size a.num ≤ R) (hn : 4*R*S ≤ N) (p : ℕ) :
    Tests (s.filter fun x => a.whole x ∧ a.centered p x) F (overhead N ^ 2 * B) := by
  let _ : NeZero a.den := ⟨a.positive.ne'⟩
  have hh (x : Point) (hx : x ∈ s) : 2*|dot a.num x| ≤ (N:ℤ) := by
    have H := dot_bound hu (size_le.mpr (hs hx))
    have ht : 2*|((dot a.num x:ℤ):ℝ)| ≤ N := by linarith
    exact_mod_cast ht
  have hm := h.modular a.num (0 : ZMod a.den)
  have hl := hm.narrow (u := (2:ℤ) • a.num) (M := N) (fun x hx => by
    rw [dot_scale_row,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact hh x (mem_filter.mp hx).1) ((p:ℤ)*a.den)
  have hr := hl.narrow (u := (-2:ℤ) • a.num) (M := N) (fun x hx => by
    rw [dot_scale_row,abs_mul,abs_neg,abs_of_pos (by decide : (0:ℤ) < 2)]
    exact hh x (mem_filter.mp (mem_filter.mp hx).1).1) ((p:ℤ)*a.den)
  rw [overhead,pow_two,mul_assoc]
  convert hr using 1
  ext x
  rw [mem_filter]
  simp only [mem_filter,Form.whole,Form.centered,ZMod.intCast_zmod_eq_zero_iff_dvd,
    dot_scale_row]
  rw [show 2 * |dot a.num x| = |2*dot a.num x| by rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)],abs_lt]
  simp only [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

namespace Quad
variable (Q : Quad p)

def admissible (I : Finset (Fin 4)) (x : Point) :=
  ∀ i ∈ I, (Q.a i).whole x ∧ (Q.a i).centered p x

theorem on_subset (h : Tests s F B) (hs : s ⊆ square S) (hu : Q.Proper R)
    (hn : 4*R*S ≤ N) (I : Finset (Fin 4)) :
    Tests (s.filter (Q.admissible I)) F (overhead N ^ (2*I.card) * B) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : s.filter (Q.admissible ∅) = s := by ext x; simp [admissible]
    simpa [he] using h
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,mul_add,mul_one,add_comm,pow_add,mul_assoc]
    have H := ih.support (Subset.trans (filter_subset _ _) hs) (hu.numerators i) hn p
    convert H using 1
    ext x
    simp [admissible, and_assoc,and_left_comm,and_comm]

variable [Fact p.Prime]

def base (S : ℝ) :=
  (3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 (Q.f 0)

theorem tests (hu : Q.Proper R) (hs : 1 ≤ S) (hn : 4*R*S ≤ N) :
    Tests (square S) Q.weight (overhead N ^ 8 * Q.base S) := by
  intro t
  have H := Q.on_subset (Q.field_tests hu hs) Subset.rfl hu hn univ t
  have he : (∑ x ∈ square S, wave t x * Q.weight x) =
      ∑ x ∈ (square S).filter (Q.admissible univ), wave t x * Q.fieldWeight (red p x) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    · next h => rw [Q.field_eq hu (fun i => h i (mem_univ i))]
    · next h =>
      have hz : Q.weight x = 0 := by
        by_contra hh
        exact h (fun i _ => Q.active x hh i)
      rw [hz,mul_zero]
  rw [he]
  simpa only [base,card_univ,Fintype.card_fin] using H

theorem region {n : ℕ} (hu : Q.Proper R) (hs : 1 ≤ S) (hn : 4*R*S ≤ N)
    (hh : Region S N n s) :
    Tests s Q.weight (overhead N ^ (n+8) * Q.base S) := by
  rw [pow_add,mul_assoc]
  exact hh.price (Q.tests hu hs hn)

end Quad

end Columns

end Plane

end
end
end Complements
