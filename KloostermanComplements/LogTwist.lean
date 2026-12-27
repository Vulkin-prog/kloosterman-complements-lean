module

public import KloostermanComplements.LogDifferences
public import KloostermanComplements.WindowPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact integer representatives for a quadratic multiplicative difference -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks

variable {h k z : ZMod p}

def liftStep (z : ZMod p) : ℝ := representative z

def twist (t : ℝ) (V : ZMod p → ℂ) (z : ZMod p) :=
  V z * additive (t*log z.val)

structure Interior (A K : ℝ) (V : ZMod p → ℂ) : Prop extends Short K V where
  scale : 1 ≤ A
  left : ∀ z, V z ≠ 0 → p / A ≤ z.val

omit [NeZero p] in
theorem norm_twist (t : ℝ) (V : ZMod p → ℂ) (z : ZMod p) : ‖twist t V z‖ = ‖V z‖ := by
  rw [twist,norm_mul,additive_norm,mul_one]

omit [NeZero p] in
theorem twist_unit (hv : UnitBound V) (t : ℝ) : UnitBound (twist t V) :=
  fun z => (norm_twist t V z).trans_le (hv z)

theorem lift_nonzero (hh : h ≠ 0) : liftStep h ≠ 0 := by
  have he : h.val ≠ 0 := fun hu => hh ((ZMod.val_eq_zero h).mp hu)
  have := h.val_lt
  have ht : representative h ≠ 0 := by unfold representative; split <;> omega
  unfold liftStep
  exact_mod_cast ht

theorem lift_le (h : ZMod p) : |liftStep h| ≤ p := by
  have := h.val_lt
  have ht : |representative h| ≤ (p:ℤ) := by
    unfold representative
    rw [abs_le]
    split <;> omega
  unfold liftStep
  exact_mod_cast ht

theorem step_val (hv : Short K V) (hz : V z ≠ 0) (hh : V (z+h) ≠ 0) :
    ((z+h).val:ℝ) = (z.val:ℝ) + liftStep h := by
  unfold liftStep
  exact_mod_cast no_wrap (hv.support z hz) (hv.support _ hh)

omit [NeZero p] in
theorem step_support (hf : four V h k z ≠ 0) :
    V z ≠ 0 ∧ V (z+h) ≠ 0 ∧ V (z+k) ≠ 0 ∧ V (z+k+h) ≠ 0 := by
  simp only [LocalCube.four,multiplicativeDerivative,star_mul,star_star] at hf
  exact ⟨fun h₀ => hf (by simp [h₀]),fun h₁ => hf (by simp [h₁]),
    fun h₂ => hf (by simp [h₂]),fun h₃ => hf (by simp [h₃])⟩

theorem inside_square (hv : Interior A K V) (hf : four V h k z ≠ 0) :
    Inside A p (liftStep h) (liftStep k) z.val := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := step_support hf
  have hb (x : ZMod p) : (x.val:ℝ) ≤ p := Nat.cast_le.mpr x.val_lt.le
  unfold Inside
  rw [← step_val hv.toShort h₀ h₂,← step_val hv.toShort h₂ h₃,← step_val hv.toShort h₀ h₁]
  exact ⟨hv.left _ h₀,hb _,hv.left _ h₃,hb _,hv.left _ h₂,hb _,hv.left _ h₁,hb _⟩

theorem additive_diff (u v : ℝ) : additive (u-v) = additive u * star (additive v) :=
  FreeNumerator.phase_sub _ _

theorem four_twist (hv : Short K V) (h k z : ZMod p) (t : ℝ) :
    four (twist t V) h k z =
      four V h k z * additive (logRatio t (liftStep h) (liftStep k) z.val) := by
  have he : four (twist t V) h k z = four V h k z *
      additive (t*(log z.val + log (z+k+h).val - log (z+k).val - log (z+h).val)) := by
    simp only [LocalCube.four,multiplicativeDerivative,twist,star_mul,star_star,
      mul_sub,mul_add,additive_diff,additive_add]
    ring
  rw [he]
  by_cases hs : four V h k z = 0
  · rw [hs,zero_mul,zero_mul]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := step_support hs
  rw [logRatio,step_val hv h₂ h₃,step_val hv h₀ h₂,step_val hv h₀ h₁]

end Mellin

end
end
end Complements
