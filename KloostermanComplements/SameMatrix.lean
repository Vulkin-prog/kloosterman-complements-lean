module

public import KloostermanComplements.PowerBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinates shared by two representations of the same matrix -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Same (w : Setting) (a z : Duo) : Prop where
  mem : Selected w z
  eq : matrix w z = matrix w a

variable {w : Setting} {a z y : Duo}

namespace Same
variable (h : Same w a z)
include h

theorem col : B w z = B w a := (Prod.mk.inj h.eq).1
theorem col' : X z = X a := (Prod.mk.inj h.eq).2
theorem one : companion w z.1 = companion w a.1 := (Prod.mk.inj h.col).1
theorem two : companion w z.2 = companion w a.2 := (Prod.mk.inj h.col).2
theorem m : z.1.1.m = a.1.1.m := (Prod.mk.inj h.col').1
theorem m' : z.2.1.m = a.2.1.m := (Prod.mk.inj h.col').2

theorem d : minor w z = minor w a := by rw [minor,minor,h.col,h.col']

theorem swap : Same w a.swap z.swap := by
  refine ⟨h.mem.swap,?_⟩
  simp only [matrix,B,X,Prod.fst_swap,Prod.snd_swap,h.one,h.two,h.m,h.m']

theorem transfer (hy : Same w a y) : Same w y z := ⟨h.mem,h.eq.trans hy.eq.symm⟩

theorem eq_q :
    minor w a*z.1.1.q = w.a*(ratio z.2*a.1.1.m-ratio z.1*a.2.1.m) := by
  simpa only [h.d,h.m,h.m'] using h.mem.recover_q

theorem eq_Q :
    minor w a*z.1.2.p*z.1.2.q =
      w.a*(ratio z.2*companion w a.1-ratio z.1*companion w a.2) := by
  simpa only [h.d,h.one,h.two] using h.mem.recover_Q

theorem gap {p : ℤ} (hp : z.1.1.p = p) :
    ratio z.1 ∣ p*a.1.1.m-companion w a.1 := by
  rw [← hp,← h.m,← h.one];exact Linked.eliminates

end Same

theorem Selected.dot_a (h : Selected w z) : Cap w.Y 6 (dot (axisA w z) (B w z)) := by
  rw [h.axes.1]
  exact ((((h.first.cap_r.mul h.first.left.cap_p).mul h.first.right.cap_p).mul
    h.cap_d).over.mul h.first.right.cap_m)

theorem Selected.dot_b (h : Selected w z) : Cap w.Y 6 (dot (axisB w z) (B w z)) := by
  rw [h.axes.2]
  exact ((((h.last.cap_r.mul h.last.left.cap_p).mul h.first.right.cap_p).mul
    h.cap_d).over.mul h.last.right.cap_m)

def obstacle (w : Setting) (z : Duo) :=
  companion w z.1 * companion w z.2 *
    (dot (axisA w z) (B w z)*dot (axisB w z) (B w z))

theorem Selected.obstacle_ne (h : Selected w z) : obstacle w z ≠ 0 :=
  mul_ne_zero (mul_ne_zero h.first.companion_pos.ne' h.last.companion_pos.ne')
    (mul_ne_zero h.left_dot h.right_dot)

theorem Selected.cap_obstacle (h : Selected w z) : |(obstacle w z:ℝ)| ≤ w.Y^256 :=
  ((h.first.cap_b.mul h.last.cap_b).mul (h.dot_a.mul h.dot_b)).final (by decide)

theorem Selected.divides_last {A : Point} (h : Selected w z) (hp : parallel A (axisB w z)) :
    z.2.1.p ∣ companion w z.2 * dot A (B w z) := by
  have hh : parallel A.swap (axisA w z.swap) := by
    unfold parallel axisA
    rw [swap_minor]
    simp only [parallel,axisB,Tag.β,Tag.α,tag,mark,det,firstRow,lastRow,
      Prod.fst_swap,Prod.snd_swap,← h.ell] at hp ⊢
    linarith
  have hd := h.swap.divides hh
  have he : dot A.swap (B w z.swap) = dot A (B w z) := by
    simp only [B,dot,Prod.fst_swap,Prod.snd_swap];ring
  rwa [he] at hd

theorem Coupled.bad {v : Coupling} (h : Coupled w v) (hc : clash w v) :
    v.2.1.1.p ∣ obstacle w v.1 ∨ v.2.2.1.p ∣ obstacle w v.1 := by
  have hh : Same w v.1 v.2 := ⟨h.right,h.eq.symm⟩
  rcases hc with (ha|hb)|(ha|hb)
  · left
    have hu := h.right.divides ha
    rw [hh.one,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _))
  · left
    have hu := h.right.divides hb
    rw [hh.one,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_left _ _))
  · right
    have hu := h.right.divides_last ha
    rw [hh.two,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_right _ _))
  · right
    have hu := h.right.divides_last hb
    rw [hh.two,hh.col] at hu
    exact hu.trans (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _))

end Amplification

end
end
end Complements
