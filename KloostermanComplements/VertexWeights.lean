module

public import KloostermanComplements.FreeVertex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting the seven vertices into the three weight classes -/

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

def singletons (F : ZMod p → ℂ) (u v y : ZMod p) :=
  star (F y)*star (F (y+u))*star (F (y+v))

def doubles (F : ZMod p → ℂ) (u v y : ZMod p) :=
  F (2*y+u)*F (2*y+v)*F (2*y+u+v)

def last (F : ZMod p → ℂ) (u v y : ZMod p) :=
  star (F (3*y+u+v))

omit [NeZero p] in
theorem singletons_unit (hf : UnitBound F) (u v : ZMod p) : UnitBound (singletons F u v) := by
  intro y
  simp only [singletons,norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _))).trans (hf _)

omit [NeZero p] in
theorem doubles_unit (hf : UnitBound F) (u v : ZMod p) : UnitBound (doubles F u v) := by
  intro y
  simp only [doubles,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _))).trans (hf _)

omit [NeZero p] in
theorem last_unit (hf : UnitBound F) (u v : ZMod p) : UnitBound (last F u v) := by
  intro y
  rw [last,norm_star]
  exact hf _

theorem star_two (F : ZMod p → ℂ) : gowersNorm 2 (star F) = gowersNorm 2 F := by
  have he : gowersNorm 2 (star F) ^ 4 = gowersNorm 2 F ^ 4 := by
    rw [gowers_two,gowers_two]
    simp_rw [ft_conjugate,norm_star]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (gowersNorm_nonneg 1 _) he.le) (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (gowersNorm_nonneg 1 _) he.ge)

theorem last_norm [Fact p.Prime] (h3 : (3:ZMod p) ≠ 0) (F : ZMod p → ℂ) (u v : ZMod p) :
    gowersNorm 2 (last F u v) = gowersNorm 2 F := by
  have he : last F u v = stretch 3 (fun x => (star F) (u+v+x)) := by
    funext y
    rw [last,stretch,Pi.star_apply,show 3*y+u+v = u+v+3*y by ring]
  rw [he,u_two_stretch h3,gowersNorm_translate,star_two]

omit [NeZero p] in
theorem slopes [Fact p.Prime] (hp : 5 ≤ p) :
    (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 ∧ (0:ZMod p) ≠ -1/2 ∧
      (-1/2:ZMod p) ≠ -2/3 ∧ (-2/3:ZMod p) ≠ 0 := by
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (show ¬ p ∣ 2 from fun h => (Nat.le_of_dvd (by decide) h).not_gt (by omega))
  have h3 : (3:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (show ¬ p ∣ 3 from fun h => (Nat.le_of_dvd (by decide) h).not_gt (by omega))
  refine ⟨h2,h3,(div_ne_zero (neg_ne_zero.mpr one_ne_zero) h2).symm,?_,
    div_ne_zero (neg_ne_zero.mpr h2) h3⟩
  intro he
  have hi := (div_eq_div_iff h2 h3).mp he
  apply one_ne_zero (α := ZMod p)
  linear_combination hi

theorem fold_three [Fact p.Prime] (hp : 5 ≤ p)
    (F : ZMod p → ℂ) (u v : ZMod p) (m n : ℤ) :
    (𝔼 y, seven F ((m:ZMod p)*n) y u v) =
      triple (singletons F u v) (doubles F u v) (last F u v) 0 (-1/2) (-2/3) m n := by
  obtain ⟨h2,h3,_⟩ := slopes hp
  refine expect_congr rfl fun y _ => ?_
  simp only [seven,singletons,doubles,last,zero_mul,add_zero]
  rw [show 2*(y+ -1/2*m*n) = 2*y-m*n by field_simp;ring,
    show 3*(y+ -2/3*m*n) = 3*y-2*(m*n) by field_simp;ring]

end Insertion

end
end
end Complements
