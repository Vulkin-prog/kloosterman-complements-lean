module

public import KloostermanComplements.SubgroupBound
public import BilinearSampling.ArcSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single periodic embedding for the factor at the origin -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Sampling.Arc

variable {l m p n : ℕ} [NeZero l] [NeZero m] [NeZero p] {x : ℤ}
  {F : (Fin 3 → Bool) → ℤ → ℂ} {B : ℝ}

def liftLine (l m : ℕ) : ℤ →+ ZMod (l*m) :=
  AddMonoidHom.mk' (fun z : ℤ => ((l*z:ℤ) : ZMod (l*m))) (by
    intro x y
    rw [mul_add,Int.cast_add])

theorem liftLine_apply (l m : ℕ) (z : ℤ) :
    liftLine l m z = ((l*z:ℤ) : ZMod (l*m)) := rfl

theorem liftLine_kernel (l m : ℕ) [NeZero l] (x : ℤ) :
    liftLine l m x = 0 ↔ (x:ZMod m) = 0 := by
  have hp : (l:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne l
  rw [liftLine_apply,ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd,mul_dvd_mul_iff_left hp]

def inclusion (l m : ℕ) [NeZero l] : ZMod m →+ ZMod (l*m) :=
  ZMod.lift m ⟨liftLine l m,(liftLine_kernel l m m).mpr (by simp)⟩

omit [NeZero m] in
theorem inclusion_cast (x : ℤ) :
    inclusion l m (x:ZMod m) = ((l*x:ℤ) : ZMod (l*m)) := by
  rw [inclusion,ZMod.lift_coe]
  rfl

omit [NeZero m] in
theorem inclusion_injective (l m : ℕ) [NeZero l] : Function.Injective (inclusion l m) := by
  rw [inclusion,ZMod.lift_injective]
  exact fun z hz => (liftLine_kernel l m z).mp hz

def padded (p n : ℕ) (f : ℤ → ℂ) := imageExtension (embed p) (block 0 n) f

omit [NeZero p] in
theorem padded_at {f : ℤ → ℂ} (hn : 2*n ≤ p) (hx : x ∈ block 0 n) :
    padded p n f (x:ZMod p) = f x :=
  imageExtension_apply (reflects hn 0).injOn f hx

omit [NeZero p] in
theorem padded_norm {f : ℤ → ℂ} (hn : 2*n ≤ p) (hb : 0 ≤ B)
    (hf : ∀ i ∈ block 0 n, ‖f i‖ ≤ B) (x : ZMod p) : ‖padded p n f x‖ ≤ B := by
  by_cases hx : x ∈ embed p '' (block 0 n : Set ℤ)
  · obtain ⟨i,hi,rfl⟩ := hx
    rw [padded,imageExtension_apply (reflects hn 0).injOn f hi]
    exact hf _ hi
  rw [padded,imageExtension_eq_zero f hx,norm_zero]
  exact hb

omit [NeZero m] in
theorem supported_multiple {f : ℤ → ℂ} (hf : ∀ i ∈ block 0 n, ¬ (l:ℤ) ∣ i → f i = 0)
    (x : ZMod (l*m)) (hx : x ∉ Set.range (inclusion l m)) : padded (l*m) n f x = 0 := by
  unfold padded imageExtension
  refine sum_eq_zero fun i hi => ?_
  split
  next he =>
      refine hf _ hi ?_
      rintro ⟨y,rfl⟩
      exact hx ⟨y,(inclusion_cast y).trans he⟩
  rfl

theorem inclusion_val (i : ZMod m) : (inclusion l m i).val = l*i.val := by
  have hn := Nat.mul_lt_mul_of_pos_left i.val_lt (NeZero.pos l)
  have he := inclusion_cast (l := l) (m := m) (i.val:ℤ)
  simp only [Int.cast_natCast,Int.cast_mul,ZMod.natCast_zmod_val] at he
  rw [he,← Nat.cast_mul,ZMod.val_cast_of_lt hn]

end LocalCube

end
end
end Complements
