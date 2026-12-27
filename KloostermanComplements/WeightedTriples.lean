module

public import KloostermanComplements.IndependentRows
public import KloostermanComplements.BadVertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent measures and the fourth window -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

def fourth (b : ℝ) (a x y : ℤ) (α ξ ζ : ℝ) :=
  (((x+y-a:ℤ):ℝ)*(ξ+ζ-α)-b)

def excluded (Z w W b : ℝ) (a : ℤ) (α : ℝ) (x y : ℤ) (ξ ζ : ℝ) :=
  Near (fourth b a x y α ξ ζ) w ∧ ¬ Simple Z W ζ

def trial (Z w W b : ℝ) (a : ℤ) (α : ℝ) (x y : ℤ) (ξ ζ : ℝ) :=
  flag (excluded Z w W b a α x y ξ ζ)

variable {ι κ τ : Type*} {M Z b : ℝ} {a x y : ℤ} {α ξ ζ : ℝ}
variable {w W C E : ℝ}

theorem cross_gate (ha : Near (a*α-b) w) (hx : Near (x*ξ-b) w) (hy : Near (y*ζ-b) w)
    (ht : Near (fourth b a x y α ξ ζ) E) :
    Near (cross a α x y ζ ξ) (E+3*w) :=
  (((ht.sub hx).sub hy).add ha).change
    (by unfold fourth cross;push_cast;ring) (le_of_eq (by ring))

theorem trial_unit : 0 ≤ trial Z w W b a α x y ξ ζ ∧ trial Z w W b a α x y ξ ζ ≤ 1 :=
  flag_le _

theorem pair_bound (X : Law ι M Z b) (Y : Law κ M Z b)
    (hc : 4 ≤ C) (hz : Threshold C Z) (hm : Z^49 ≤ M) (hW : Z^47/M^2 ≤ W)
    (ha : a ∈ dyad M) (he : Near (a*α-b) (Z/M)) :
    pairMean X Y (trial Z (Z/M) W b a α) ≤ M^2/(C*Z) := by
  obtain ⟨g,f,hg,hf,hu⟩ := independent X Y (hz.marker hm) hz.one
    (W := trial Z (Z/M) W b a α) (fun _ _ _ _ => trial_unit)
  refine hu.trans (bad_pairs (f := f) (g := g) (α := α) (b := b) hz hm ha hW
    (fun x y => excluded Z (Z/M) W b a α x y (g x) (f y)) ?_)
  intro y hy x hx ht
  have hp := zero_lt_one.trans_le (hz.marker hm)
  have hz' := zero_lt_one.trans_le hz.one
  have ht' : 4*Z ≤ C*Z := mul_le_mul_of_nonneg_right hc hz'.le
  refine ⟨(hf _ hy).mono (div_le_div_of_nonneg_right (by linarith) hp.le),ht.2,?_⟩
  refine (cross_gate he (hg _ hx) (hf _ hy) ht.1).mono ?_
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right ht' hp.le)

def tripleMass (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b) (W : ℝ) :=
  ∑ a ∈ dyad M, A.mean a fun α => pairMean X Y (trial Z (Z/M) W b a α)

theorem triple_bound (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b)
    (hc : 4 ≤ C) (hz : Threshold C Z) (hm : Z^49 ≤ M) (hW : Z^47/M^2 ≤ W) :
    tripleMass A X Y W ≤ 2*M^3/(C*Z) := by
  have hp := zero_lt_one.trans_le (hz.marker hm)
  have hz' := zero_lt_one.trans_le hz.one
  have hc' := zero_lt_one.trans_le hz.constant
  have he (a : ℤ) (ha : a ∈ dyad M) :
      A.mean a (fun α => pairMean X Y (trial Z (Z/M) W b a α)) ≤ M^2/(C*Z) :=
    A.bounded ha (by positivity)
      (fun _ => pair_mean_nonneg _ _ fun _ _ _ _ => trial_unit)
      (fun _ hh => pair_bound X Y hc hz hm hW ha hh)
  have ht := sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_right (dyad_bound (hz.marker hm))
    (by positivity)).trans_eq (by ring))

end Rows

end
end
end Complements
