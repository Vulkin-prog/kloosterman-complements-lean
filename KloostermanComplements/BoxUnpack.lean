module

public import KloostermanComplements.BoxReplace
public import KloostermanComplements.DenominatorBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conditioning on the three original draws and the vertical base -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K : Type*} [AddCommGroup K] [Fintype K]

theorem regroup (X Y Z A B C : Kernel K) (G : K → K → K → ℝ) :
    (Z.plus C).run (fun w => (Y.plus B).run fun v =>
      (X.plus A).run fun u => G u v w) =
    Z.run (fun w => Y.run fun v => X.run fun u => C.run fun c =>
      B.run fun b => A.run fun a => G (u+a) (v+b) (w+c)) := by
  simp only [Kernel.plus]
  refine congrArg Z.run <| funext fun w => ?_
  rw [C.commute]
  refine congrArg Y.run <| funext fun v => ?_
  rw [X.commute]
  refine congrArg C.run <| funext fun c => ?_
  rw [B.commute]

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}

def atDraw (r s t D E F : ℝ) (V : Cylinder h p → ℂ) (u v w : Cylinder h p) :=
  𝔼 a, fixed r s t D E F V a u.1 v.1 w.1 u.2 v.2 w.2

theorem atDraw_eq (r s t D E F : ℝ) (V : Cylinder h p → ℂ) (u v w : Cylinder h p) :
    (augment h p t F).run (fun c => (augment h p s E).run fun b =>
      (augment h p r D).run fun a =>
        delta (diff (diff V (w+c)) (v+b)) (u+a)) = atDraw r s t D E F V u v w := by
  unfold atDraw fixed shiftedProduct
  have he (f : Cylinder h p → ℂ) (z : Cylinder h p) :
      delta f z = 𝔼 a, 𝔼 b, (diff f z (a,b)).re := by rw [delta,expect_re,pairs]
  simp_rw [he]
  simp only [Kernel.run_expect]
  refine expect_congr rfl fun m _ => expect_congr rfl fun x _ => ?_
  rw [augment_only]
  refine congrArg (augment h p t F).run <| funext fun c => ?_
  rw [augment_only]
  refine congrArg (augment h p s E).run <| funext fun b => ?_
  rw [augment_only]
  refine congrArg (augment h p r D).run <| funext fun a => ?_
  simp only [show ∀ x y : Cylinder h p, x+(0,y.2) = (x.1,x.2+y.2) from
    fun x y => Prod.ext (add_zero _) rfl,tri]

theorem unpack (R T : ℕ) (θ : ZMod p) (r s t D E F : ℝ) (V : Cylinder h p → ℂ) :
    box (tilted h R T θ r D) (tilted h R T θ s E) (tilted h R T θ t F) V =
    𝔼 d₃ : Sample R T, 𝔼 d₂ : Sample R T, 𝔼 d₁ : Sample R T,
      atDraw r s t D E F V (jump h θ d₁) (jump h θ d₂) (jump h θ d₃) := by
  unfold box tilted
  rw [regroup _ _ _ _ _ _ (fun u v w => delta (diff (diff V w) v) u)]
  simp_rw [atDraw_eq]
  rfl

end Spectrum

end
end
end Complements
