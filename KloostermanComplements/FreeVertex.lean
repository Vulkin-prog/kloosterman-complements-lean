module

public import KloostermanComplements.OriginCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three independent coordinates at the seven nonzero vertices -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Insertion

open Sampling.Cubes Spectrum Products Shifts Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {j : ℕ} {B F G H V W : ZMod p → ℂ}
  {M N S C L T Y R : ℝ} {a b : ℤ → ℂ} {i k : ℤ}

def seven (F : ZMod p → ℂ) (x y u v : ZMod p) :=
  star (F y)*star (F (y+u))*star (F (y+v)) *
    (F (2*y-x+u)*F (2*y-x+v)*F (2*y-x+u+v)) *
    star (F (3*y-2*x+u+v))

def remainder (F : ZMod p → ℂ) (x : ZMod p) :=
  𝔼 u, 𝔼 v, 𝔼 y, seven F x y u v

omit [NeZero p] in
theorem seven_identity (B F : ZMod p → ℂ) (x h u v : ZMod p) :
    side B F h (h+u) x * star (side F F h (h+u) (x+h+v)) =
      B x * seven F x (x+h) u v := by
  simp only [side,seven,star_mul,star_star]
  rw [show x+(h+u) = x+h+u by ring,
    show x+h+(h+u) = 2*(x+h)-x+u by ring,
    show x+h+v+h+(h+u) = 3*(x+h)-2*x+u+v by ring,
    show x+h+v+h = 2*(x+h)-x+v by ring,
    show x+h+v+(h+u) = 2*(x+h)-x+u+v by ring]
  ring

theorem seven_average (B F : ZMod p → ℂ) (x h : ZMod p) :
    (𝔼 k, side B F h k x * star (𝔼 w, side F F h k w)) =
      𝔼 u, 𝔼 v, B x * seven F x (x+h) u v := by
  symm
  refine Fintype.expect_equiv (Equiv.addLeft h) _ _ fun u => ?_
  rw [Equiv.coe_addLeft,← expect_star,mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft (x+h)) _ _ fun v => ?_
  exact (seven_identity B F x h u v).symm

theorem expose_origin (B F : ZMod p → ℂ) :
    insertAt 3 B F = 𝔼 x, B x * remainder F x := by
  rw [square_faces]
  simp_rw [expect_mul]
  have he (h : ZMod p) :
      (𝔼 k, 𝔼 x, side B F h k x * star (𝔼 w, side F F h k w)) =
        𝔼 x, 𝔼 u, 𝔼 v, B x * seven F x (x+h) u v := by
    rw [expect_comm]
    exact expect_congr rfl fun x _ => seven_average B F x h
  simp_rw [he]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm,remainder,mul_expect]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm,mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [← mul_expect]
  exact congrArg (B x * ·) (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl)

theorem insert_sub (F G H : ZMod p → ℂ) :
    insertAt 3 (G-H) F = insertAt 3 G F - insertAt 3 H F := by
  simp only [expose_origin,Pi.sub_apply,sub_mul,expect_sub_distrib]

theorem insert_add (F G H : ZMod p → ℂ) :
    insertAt 3 (G+H) F = insertAt 3 G F + insertAt 3 H F := by
  simp only [expose_origin,Pi.add_apply,add_mul,expect_add_distrib]

theorem two_insertions (F G H : ZMod p → ℂ) (he : F = G-H) :
    gowersNorm 3 F ^ 8 ≤ ‖insertAt 3 G F‖ + ‖insertAt 3 H F‖ := by
  rw [← norm_cube]
  have hh : insertAt 3 F F = insertAt 3 (G-H) F := congrArg (fun V => insertAt 3 V F) he
  rw [hh]
  rw [insert_sub]
  exact norm_sub_le _ _

end Insertion

end
end
end Complements
