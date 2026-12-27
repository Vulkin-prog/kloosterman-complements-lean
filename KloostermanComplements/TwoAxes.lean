module

public import KloostermanComplements.Strands
import Mathlib.Tactic.Abel

/-! # An exact formula for the box moment of a two-variable phase -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rectangles
open Sampling.Cubes Sampling.Poles
open scoped BigOperators

variable {K : Type*} [AddCommGroup K] [Fintype K] {m j : ℕ}

theorem one_step (j : ℕ) (g : K → ℂ) (u : K) :
    boxPhaseMoment (j+1) (fun t : Fin (j+1) → K => g (u + ∑ i, t i)) =
    𝔼 d, 𝔼 x, boxPhaseMoment j
      (fun t : Fin j → K => multiplicativeDerivative g d (x + ∑ i, t i)) := by
  rw [boxPhaseMoment_succ, ← step_average u (fun d x => boxPhaseMoment j
    (fun t : Fin j → K => multiplicativeDerivative g d (x + ∑ i, t i)))]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => congrArg _ ?_
  funext t
  simp only [boxTailPhase, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    multiplicativeDerivative]
  rw [show (u+a) + (∑ i, t i) + (b-a) = u+(b+∑ i, t i) by abel, add_assoc]

theorem one_average (j : ℕ) (g : K → ℂ) :
    (𝔼 u, boxPhaseMoment j (fun t : Fin j → K => g (u + ∑ i, t i))) =
      gowersMoment j g := by
  induction j generalizing g with
  | zero => simp [boxPhaseMoment_zero, gowersMoment]
  | succ j ih =>
    simp only [one_step, Fintype.expect_const]
    rw [gowersMoment]
    exact expect_congr rfl fun d _ => ih (multiplicativeDerivative g d)

theorem one_cubes (hj : 0 < j) (g : K → ℂ) (u : K) :
    boxPhaseMoment j (fun t : Fin j → K => g (u + ∑ i, t i)) = gowersMoment j g := by
  rw [← one_average]
  cases j with
  | zero => omega
  | succ j => simp only [one_step, Fintype.expect_const]

/-- Each column in the first block moves only the first argument of F.
Each column in the second block moves only the second argument. -/
def panel (m j : ℕ) (F : K → K → ℂ) (u v : K) (t : Fin (m+j) → K) :=
  F (u+∑ i, t (front m j i)) (v+∑ i, t (back m j i))

def differenced (F : K → K → ℂ) (h : Fin j → K) (x y : K) :=
  mixedCubeProduct (fun _ x => F x y) h x

theorem panel_moment (hm : 0 < m) (hj : 0 < j) (F : K → K → ℂ) (u v : K) :
    boxPhaseMoment (m+j) (panel m j F u v) =
    𝔼 h : Fin j → K, 𝔼 x, gowersMoment m (differenced F h x) := by
  let f (x : K) (t : Fin m → K) := F x (v+∑ i, t i)
  change boxPhaseMoment (m+j) (slides j f u) = _
  rw [slide_cubes hj]
  exact expect_congr rfl fun h _ => expect_congr rfl fun x _ =>
    one_cubes hm (differenced F h x) v

end Rectangles

end
end
end Complements
