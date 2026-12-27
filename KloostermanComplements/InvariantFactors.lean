module

public import KloostermanComplements.OneRemoval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy along directions that preserve a factor on the support -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Shifts Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ : Type*} [AddCommGroup K] [Fintype K] [Fintype ι] [Nonempty ι]
  [Fintype κ] [Nonempty κ] {X : ι → K} {Y : κ → K} {V A B : K → ℂ}

def fixedAlong (X : ι → K) (V A : K → ℂ) :=
  ∀ z, V z ≠ 0 → ∀ s, A (z+step X s) = A z

theorem peel (ha : UnitBound A) (hf : fixedAlong X V A) :
    ‖𝔼 z, V z*A z‖^2 ≤ oneBox X V := by
  refine le_trans (le_of_eq ?_) (single_cs X V A ha)
  have he : Shifts.single X V A = 𝔼 z, V z*A z := by
    refine (expect_congr rfl fun s _ => ?_).trans (Fintype.expect_const _)
    refine expect_congr rfl fun z _ => ?_
    by_cases hz : V z = 0
    · simp [hz]
    rw [hf z hz]
  rw [he]

omit [Fintype K] [Fintype ι] [Nonempty ι] in
theorem fixedAlong.diff (hf : fixedAlong X V A) (y : K) :
    fixedAlong X (Shifts.diff V y) (Shifts.diff A y) := by
  intro z hz s
  simp only [Shifts.diff,multiplicativeDerivative,mul_ne_zero_iff,star_ne_zero] at hz
  simp only [Shifts.diff,multiplicativeDerivative,add_right_comm z (step X s) y,
    hf _ hz.1,hf _ hz.2]

theorem two_peel (ha : UnitBound A) (hb : UnitBound B) (hf : fixedAlong X V A)
    (hg : fixedAlong Y V B) :
    ‖𝔼 z, V z*A z*B z‖^4 ≤ two X Y V := by
  have hh : fixedAlong Y (fun z => V z*A z) B :=
    fun z hz => hg z (left_ne_zero_of_mul hz)
  rw [show 4 = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (peel hb hh) 2).trans ?_
  unfold oneBox two
  refine (real_mean_sq _).trans (expect_le_expect fun s _ => ?_)
  refine le_trans (le_of_eq ?_) (peel (ha.diff _) (hf.diff (step Y s)))
  congr 2
  refine expect_congr rfl fun z _ => ?_
  simp only [Shifts.diff,multiplicativeDerivative,star_mul];ring

end Products

end
end
end Complements
