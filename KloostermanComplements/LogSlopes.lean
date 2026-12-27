module

public import KloostermanComplements.FirstDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive monotone extension of the reciprocal derivative factors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

def wall (A q x : ℝ) := (max (q/A) (min (2*q) x))⁻¹

def shape (A q a b x : ℝ) :=
  (wall A q x + wall A q (x+b+a)) * wall A q (x+b) * wall A q (x+a)

theorem wall_anti (ha : 1 ≤ A) (hq : 0 < q) : Antitone (wall A q) := by
  intro u v huv
  have ha' := zero_lt_one.trans_le ha
  have hp : 0 < max (q/A) (min (2*q) u) := lt_max_of_lt_left (by positivity)
  have he := max_le_max (le_refl (q/A)) (min_le_min (le_refl (2*q)) huv)
  simpa only [wall,one_div] using one_div_le_one_div_of_le hp he

theorem wall_bounds (ha : 1 ≤ A) (hq : 0 < q) (x : ℝ) :
    (2*q)⁻¹ ≤ wall A q x ∧ wall A q x ≤ A/q := by
  have ha' := zero_lt_one.trans_le ha
  have hp := div_pos hq ha'
  have hu : q/A ≤ max (q/A) (min (2*q) x) := le_max_left _ _
  have hb : max (q/A) (min (2*q) x) ≤ 2*q := by
    refine max_le ?_ (min_le_left _ _)
    linarith [div_le_self hq.le ha]
  constructor
  · simpa only [wall,one_div] using one_div_le_one_div_of_le (hp.trans_le hu) hb
  simpa only [wall,one_div,inv_div] using one_div_le_one_div_of_le hp hu

theorem wall_pos (ha : 1 ≤ A) (hq : 0 < q) (u : ℝ) : 0 < wall A q u :=
  lt_of_lt_of_le (by positivity) (wall_bounds ha hq u).1

theorem wall_eq (hx : q/A ≤ x) (hx' : x ≤ 2*q) : wall A q x = x⁻¹ := by
  rw [wall,min_eq_right hx',max_eq_right hx]

theorem shape_anti (ha : 1 ≤ A) (hq : 0 < q) (a b : ℝ) :
    Antitone (shape A q a b) := by
  intro u v huv
  have hw := wall_anti ha hq
  have hp := wall_pos ha hq
  refine mul_le_mul ?_ (hw (by linarith)) (hp _).le
    (mul_nonneg (add_nonneg (hp _).le (hp _).le) (hp _).le)
  exact mul_le_mul (add_le_add (hw huv) (hw (by linarith)))
    (hw (by linarith)) (hp _).le (add_nonneg (hp _).le (hp _).le)

theorem shape_bounds (ha : 1 ≤ A) (hq : 0 < q) (a b x : ℝ) :
    1/(4*q^3) ≤ shape A q a b x ∧ shape A q a b x ≤ 2*A^3/q^3 := by
  have hl := fun z => (wall_bounds ha hq z).1
  have hu := fun z => (wall_bounds ha hq z).2
  have hp := wall_pos ha hq
  have ha' := zero_lt_one.trans_le ha
  have h₁ : 1/(4*q^3) = ((2*q)⁻¹+(2*q)⁻¹)*(2*q)⁻¹*(2*q)⁻¹ := by ring
  have h₂ : 2*A^3/q^3 = (A/q + A/q)*(A/q)*(A/q) := by ring
  rw [h₁,h₂,shape]
  constructor
  · exact mul_le_mul (mul_le_mul (add_le_add (hl _) (hl _)) (hl _) (by positivity)
      (add_nonneg (hp _).le (hp _).le)) (hl _) (by positivity)
      (mul_nonneg (add_nonneg (hp _).le (hp _).le) (hp _).le)
  exact mul_le_mul (mul_le_mul (add_le_add (hu _) (hu _)) (hu _) (hp _).le
    (by positivity)) (hu _) (hp _).le (by positivity)

def Inside (A q a b x : ℝ) :=
  q/A ≤ x ∧ x ≤ q ∧ q/A ≤ x+b+a ∧ x+b+a ≤ q ∧
  q/A ≤ x+b ∧ x+b ≤ q ∧ q/A ≤ x+a ∧ x+a ≤ q

def logRatio (t a b x : ℝ) :=
  t * (log x + log (x+b+a) - log (x+b) - log (x+a))

end Mellin

end
end
end Complements
