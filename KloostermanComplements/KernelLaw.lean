module

public import KloostermanComplements.CyclicTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive finite averaging operators and their exchange laws -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Kernel (K : Type*) where
  run : (K → ℝ) → ℝ
  mono : ∀ {f g : K → ℝ}, (∀ x, f x ≤ g x) → run f ≤ run g
  add : ∀ f g : K → ℝ, run (fun i => f i + g i) = run f + run g
  mul : ∀ (c : ℝ) (f : K → ℝ), run (fun i => c*f i) = c*run f

namespace Kernel

variable {K Z ι : Type*}

def mass (A : Kernel K) := A.run (fun _ => 1)

theorem const (A : Kernel K) (c : ℝ) : A.run (fun _ => c) = c*A.mass := by
  simpa only [mul_one,mass] using A.mul c (fun _ => 1)

theorem zero (A : Kernel K) : A.run (fun _ => 0) = 0 := by rw [A.const,zero_mul]

theorem mass_nn (A : Kernel K) : 0 ≤ A.mass :=
  A.zero.ge.trans (A.mono fun _ => zero_le_one)

theorem run_sum (A : Kernel K) (s : Finset ι) (G : K → ι → ℝ) :
    A.run (fun x => ∑ i ∈ s, G x i) = ∑ i ∈ s, A.run (fun x => G x i) := by
  induction s using Finset.induction_on with
  | empty => simp [A.zero]
  | @insert x s hn ih => simp only [sum_insert hn,A.add,ih]

theorem represent [Fintype K] (A : Kernel K) (F : K → ℝ) :
    A.run F = ∑ x, F x * A.run (fun z => if x = z then 1 else 0) := by
  simp_rw [← A.mul,← run_sum A univ (fun z x => F x * (if x = z then 1 else 0))]
  simp

theorem commute [Fintype K] (A : Kernel K) (B : Kernel Z) (F : K → Z → ℝ) :
    A.run (fun x => B.run (F x)) = B.run (fun z => A.run fun x => F x z) := by
  rw [A.represent]
  conv_rhs => arg 2;ext z;rw [A.represent]
  rw [B.run_sum]
  exact sum_congr rfl fun x _ => by
    rw [mul_comm,← B.mul];exact congrArg B.run (funext fun _ => mul_comm _ _)

theorem run_expect (A : Kernel K) (s : Finset ι) (G : K → ι → ℝ) :
    A.run (fun x => 𝔼 i ∈ s, G x i) = 𝔼 i ∈ s, A.run (fun x => G x i) := by
  simp_rw [expect_eq_sum_div_card,div_eq_inv_mul,A.mul,A.run_sum]

end Kernel

end Spectrum

end
end
end Complements
