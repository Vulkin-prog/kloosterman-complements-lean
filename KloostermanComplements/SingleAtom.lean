module

public import KloostermanComplements.ScalePatch
public import KloostermanComplements.PeriodCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A mixed cube with a primitive character and one prescribed divisor -/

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

open Shifts

variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {U : ℝ} {a : ℤ → ℂ}

omit [NeZero d] in
theorem atom_weight (hd : d ∣ m) (χ : DirichletCharacter ℂ d)
    (a : ℤ → ℂ) (hn : 2*n ≤ m) :
    padded m n (fun z => a z * χ z) =
      mixedWeight hd (padded m n a) (fun y => χ y) := by
  funext x
  rw [padded_val hn,mixedWeight,padded_val hn]
  have hr : reduce hd x = (x.val:ZMod d) := by
    simpa only [ZMod.natCast_zmod_val] using reduce_nat hd x.val
  rw [hr,Int.cast_natCast]
  split <;> simp

theorem atom_norm (hd : d ∣ m) (hχ : χ.IsPrimitive) (hn : 2*n ≤ m)
    (ha : ∀ i ∈ block 0 n, ‖a i‖ ≤ 1) (hu : 0 ≤ U)
    (he : min (gowersNorm 3 (padded m n a) ^ 8) (d.divisors.card / √(d:ℝ)) +
        8*d*drift (padded m n a) 1 ≤ U^8) :
    gowersNorm 3 (padded m n (fun z => a z * χ z)) ≤ U := by
  rw [atom_weight hd χ a hn]
  exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hu
    ((primitive_weighted hd (padded_norm hn zero_le_one ha) hχ).trans he)

theorem one_atom (hp : 2*(l*n) ≤ p) (hm : 2*n ≤ m) (hmp : l*m ≤ 2*p)
    (hd : d ∣ m) (hχ : χ.IsPrimitive)
    (hs : ∀ i ∈ block 0 (l*n), ¬ (l:ℤ) ∣ i → F (corner 3) i = 0)
    (hor : ∀ i : ℤ, F (corner 3) (l*i) = a i * χ i)
    (hB : 0 ≤ B) (hf : ∀ ω, ω ≠ corner 3 → ∀ i ∈ block 0 (l*n), ‖F ω i‖ ≤ B)
    (ha : ∀ i ∈ block 0 n, ‖a i‖ ≤ 1) (hu : 0 ≤ U)
    (he : min (gowersNorm 3 (padded m n a) ^ 8) (d.divisors.card / √(d:ℝ)) +
        8*d*drift (padded m n a) 1 ≤ U^8) :
    ‖mixedGowersMoment 3 (fun ω => padded p (l*n) (F ω))‖ ≤ 16 * U * B^7 / l := by
  have hn := atom_norm hd hχ hm ha hu he
  have hP : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : (l:ℝ)*m/p ≤ 2 := (div_le_iff₀ hP).mpr (by exact_mod_cast hmp)
  have ht := change_multiple hp hm hs hB hf
  simp_rw [hor] at ht
  refine ht.trans ?_
  have hi := pow_le_pow_left₀ (by positivity) hc 4
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/(l:ℝ)))
    (mul_le_mul_of_nonneg_right hn (pow_nonneg hB 7))
    (mul_nonneg (gowersNorm_nonneg 2 _) (pow_nonneg hB 7)) (by positivity)).trans_eq (by ring)

end LocalCube

end
end
end Complements
