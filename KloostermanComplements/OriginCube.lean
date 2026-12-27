module

public import KloostermanComplements.ThreeSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A free function at the origin of a cube -/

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

def initial (j : ℕ) (B F : ZMod p → ℂ) (ω : Fin j → Bool) :=
  if ω = fun _ => false then B else F

def insertAt (j : ℕ) (B F : ZMod p → ℂ) :=
  mixedGowersMoment j (initial j B F)

omit [NeZero p] in
theorem initial_left (B F : ZMod p → ℂ) (ω : Fin j → Bool) :
    initial (j+1) B F (Fin.cons false ω) = initial j B F ω := by
  have he : Fin.cons false ω = (fun _ : Fin (j+1) => false) ↔ ω = fun _ => false := by
    constructor
    · intro h
      funext i
      simpa using congrFun h i.succ
    rintro rfl
    funext i
    exact Fin.cases rfl (fun _ => by simp) i
  simp only [initial,he]

omit [NeZero p] in
theorem initial_right (B F : ZMod p → ℂ) (ω : Fin j → Bool) :
    initial (j+1) B F (Fin.cons true ω) = F := by
  exact ite_eq_right fun he => by simpa using congrFun he 0

theorem insert_const (j : ℕ) (F : ZMod p → ℂ) :
    insertAt j F F = gowersMoment j F := by
  have he : initial j F F = fun _ => F := by funext ω; simp [initial]
  rw [insertAt,he,mixedGowersMoment_const]

theorem insert_succ (j : ℕ) (B F : ZMod p → ℂ) :
    insertAt (j+1) B F = 𝔼 h, insertAt j (crossDerivative B F h) (multiplicativeDerivative F h) := by
  rw [insertAt,mixedGowersMoment]
  refine expect_congr rfl fun h _ => ?_
  unfold insertAt
  refine congrArg (mixedGowersMoment j) ?_
  funext ω
  rw [initial_left,initial_right,initial,initial]
  split <;> rfl

theorem insert_first (B F : ZMod p → ℂ) :
    insertAt 1 B F = (𝔼 x, B x) * star (𝔼 x, F x) := by
  have he : (default : Fin 0 → Bool) = fun _ => false := Subsingleton.elim _ _
  rw [insertAt,mixedGowersMoment_one,initial_left,initial_right,initial,ite_eq_left he]

def side (B F : ZMod p → ℂ) (h k x : ZMod p) :=
  B x * star (F (x+h)) * star (F (x+k)) * F (x+h+k)

omit [NeZero p] in
theorem side_eq (B F : ZMod p → ℂ) (h k : ZMod p) :
    crossDerivative (crossDerivative B F h) (multiplicativeDerivative F h) k = side B F h k := by
  funext x
  simp only [crossDerivative,multiplicativeDerivative,side,star_mul,star_star]
  rw [add_right_comm x k h];ring

theorem square_faces (B F : ZMod p → ℂ) :
    insertAt 3 B F = 𝔼 h, 𝔼 k,
      (𝔼 x, side B F h k x) * star (𝔼 x, side F F h k x) := by
  rw [insert_succ]
  refine expect_congr rfl fun h _ => ?_
  rw [insert_succ]
  exact expect_congr rfl fun k _ => by
    rw [insert_first,side_eq,← side_eq F F]
    rfl

theorem face_square (F : ZMod p → ℂ) :
    (𝔼 h, 𝔼 k, ‖𝔼 x, side F F h k x‖^2) = gowersNorm 3 F ^ 8 := by
  have he := gowersNorm_pow 2 F
  rw [← insert_const,square_faces] at he
  simp_rw [expect_re,mul_star_re_eq_norm_sq] at he
  exact he.symm

theorem norm_cube (F : ZMod p → ℂ) :
    ‖insertAt 3 F F‖ = gowersNorm 3 F ^ 8 := by
  rw [insert_const]
  exact (norm_gowersMoment 2 F).trans (gowersNorm_pow 2 F).symm

end Insertion

end
end
end Complements
