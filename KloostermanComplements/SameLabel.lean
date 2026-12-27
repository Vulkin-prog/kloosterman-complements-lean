module

public import KloostermanComplements.BoxEntries
public import KloostermanComplements.GroupCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Horizontal restriction by counting samples with a common label -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι J : Type*} [Fintype ι] [DecidableEq J]

def same (v : ι → J) (i : ι) := univ.filter fun j => v j = v i

theorem label_cauchy {v : ι → J} {L : Finset J} (hl : ∀ i, v i ∈ L) (F : ι → ℂ) :
    ‖∑ i, F i‖^2 ≤ L.card * ∑ i, ∑ j ∈ same v i, (F i*star (F j)).re := by
  let G (t : J) := ∑ i : ι with v i = t, F i
  have he : ∑ t ∈ L, G t = ∑ i, F i :=
    sum_fiberwise_of_maps_to (fun i _ => hl i) F
  have ht := Plane.square_mean_le L G (fun _ => 1) (fun _ => by simp)
  simp only [one_mul,he] at ht
  refine ht.trans_eq ?_
  congr 1
  conv_rhs => rw [← sum_fiberwise_of_maps_to (s := univ) (fun i _ => hl i)]
  refine sum_congr rfl fun t _ => ?_
  simp only [Plane.re_square,G,star_sum,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [same,(mem_filter.mp hi).2]

theorem normalized_cauchy [Nonempty ι] {v : ι → J} {L : Finset J} (hl : ∀ i, v i ∈ L)
    (F : ι → ℂ) :
    (Fintype.card ι:ℝ)^2 * ‖𝔼 i, F i‖^2 ≤
      L.card * ∑ i, ∑ j ∈ same v i, (F i*star (F j)).re := by
  have h : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,div_pow,
    mul_div_cancel₀ _ (by positivity)]
  exact label_cauchy hl _

variable [AddCommGroup K] [Fintype K]

def delta (V : K → ℂ) (h : K) := (𝔼 z, diff V h z).re

theorem delta_move (V : K → ℂ) (a b : K) :
    (𝔼 z, (V (z+a)*star (V (z+b))).re) = delta V (b-a) := by
  rw [delta,← expect_re]
  refine congrArg Complex.re (Fintype.expect_equiv (Equiv.addRight a) _ _ ?_)
  intro z
  simp only [Equiv.coe_addRight,diff,multiplicativeDerivative,show z+a+(b-a) = z+b by abel]

theorem same_one [Nonempty ι] {v : ι → J} {L : Finset J} (hl : ∀ i, v i ∈ L)
    (W : ι → K) (V : K → ℂ) :
    (Fintype.card ι:ℝ)^2 * oneBox W V ≤
      L.card * ∑ i, ∑ j ∈ same v i, delta V (W j-W i) := by
  rw [one_square,mul_expect]
  refine (expect_le_expect (fun z _ => normalized_cauchy hl (fun i => V (z+W i)))).trans_eq ?_
  simp_rw [← mul_expect,expect_sum_comm,delta_move]

end Shifts

end
end
end Complements
