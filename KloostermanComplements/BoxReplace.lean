module

public import KloostermanComplements.ReplaceStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent replacement of three positive step laws -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K : Type*} [AddCommGroup K] [Fintype K]

def box (A B C : Kernel K) (V : K → ℂ) :=
  C.run fun c => B.run fun b => A.run (delta (diff (diff V c) b))

def dominates (A A' : Kernel K) (E : ℝ) :=
  ∀ V : K → ℂ, UnitBound V → A.run (delta V) ≤ A'.run (delta V) + E

variable {V : K → ℂ} {E F G : ℝ} {A A' B B' C C' : Kernel K}

theorem rotate (A B C : Kernel K) (V : K → ℂ) : box A B C V = box B C A V := by
  unfold box
  rw [A.commute]
  refine congrArg C.run <| funext fun c => ?_
  rw [A.commute]
  refine congrArg B.run <| funext fun b => congrArg A.run <| funext fun a => ?_
  unfold delta
  rw [show diff (diff (diff V c) b) a = diff (diff (diff V c) a) b from
    multiplicativeDerivative_comm _ _ _,show diff (diff V c) a = diff (diff V a) c from
    multiplicativeDerivative_comm _ _ _]

theorem dominates.box (ha : dominates A A' E) (B C : Kernel K) (hv : UnitBound V) :
    Spectrum.box A B C V ≤ Spectrum.box A' B C V + E*B.mass*C.mass := by
  have he (c : K) (b : K) := ha _ ((hv.diff c).diff b)
  refine (C.mono (fun c => B.mono (he c))).trans_eq ?_
  simp_rw [B.add,B.const,C.add,C.const]
  rfl

theorem three_cost (ha : dominates A A' E) (hb : dominates B B' F)
    (hc : dominates C C' G) (hB : B.mass = 1) (hC : C.mass = 1) (hv : UnitBound V) :
    box A B C V ≤ box A' B' C' V + (E+F*A'.mass+G*A'.mass*B'.mass) := by
  have he := ha.box B C hv
  have hf := hb.box C A' hv
  have hg := hc.box A' B' hv
  rw [hB,hC,rotate A' B C] at he
  rw [hC,rotate B' C A'] at hf
  rw [rotate C' A' B'] at hg
  linarith

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}

theorem box_raw (R T : ℕ) (θ : ZMod p) (V : Cylinder h p → ℂ) :
    box (stepLaw h R T θ) (stepLaw h R T θ) (stepLaw h R T θ) V =
    independent (Shifts.slope (R := R) h T θ) V := by
  let X := Shifts.slope (R := R) h T θ
  have he (F : Cylinder h p → ℂ) :
      (stepLaw h R T θ).run (fun b => (stepLaw h R T θ).run (delta (diff F b))) =
        𝔼 i, 𝔼 j, two (X i) (X j) F := by
    change raw R T θ (fun b => raw R T θ (delta (diff F b))) = _
    rw [raw,pairs]
    simp_rw [raw_one]
    rw [expect_comm (f := fun i j => two (X i) (X j) F)]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [box]
  simp_rw [he]
  change raw R T θ (fun c => 𝔼 i, 𝔼 j, two (X i) (X j) (diff V c)) = _
  rw [raw,pairs]
  refine expect_congr rfl fun k _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

variable [NeZero R] [NeZero T] {D r s t : ℝ}

theorem tilt_box (θ : ZMod p) {U : Cylinder h p → ℂ}
    (h₁ : Ready p R T D r) (h₂ : Ready p R T (D^2) s) (h₃ : Ready p R T (D^4) t)
    (hu : UnitBound U) :
    independent (Shifts.slope (R := R) h T θ) U ≤
      box (tilted h R T θ r D) (tilted h R T θ s (D^2)) (tilted h R T θ t (D^4)) U +
      151007233/D := by
  have hd := zero_lt_one.trans_le h₁.d
  have ha : dominates (stepLaw h R T θ) (tilted h R T θ r D) (1/D) :=
    fun _ hv => replace_one θ hv h₁
  have hb : dominates (stepLaw h R T θ) (tilted h R T θ s (D^2)) (1/D^2) :=
    fun _ hv => replace_one θ hv h₂
  have hc : dominates (stepLaw h R T θ) (tilted h R T θ t (D^4)) (1/D^4) :=
    fun _ hv => replace_one θ hv h₃
  rw [← box_raw]
  refine (three_cost ha hb hc (step_mass _ _) (step_mass _ _) hu).trans ?_
  have hA := tilt_mass h R T θ h₁.d h₁.width
  have hB := tilt_mass h R T θ h₂.d h₂.width
  refine add_le_add_right ((add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left hA (by positivity)) _)
    (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hB
      (Kernel.mass_nn _) (by positivity))).trans_eq ?_) _
  field_simp
  ring

end Spectrum

end
end
end Complements
