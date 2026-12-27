module

public import KloostermanComplements.TwoAxes
public import KloostermanComplements.DirectionsMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Gowers bound for any number of linear forms on the finite plane -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {K : Type*} [Field K] {j : ℕ} {u : K × K} {A : Fin j → K × K}
    {f : K → ℂ} {g : Fin j → K → ℂ}

def along (u v : K × K) (z : K) := (z / det v u) • perp v

theorem along_head {v : K × K} (h : det u v ≠ 0) (z : K) :
    dot u (along u v z) = z := by
  have hn : det v u ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr h
  have he : dot u (along u v z) = z / det v u * det v u := by
    simp [along,dot,perp,det]
    ring
  exact he.trans (div_mul_cancel₀ _ hn)

theorem along_same (u v : K × K) (z : K) :
    dot v (along u v z) = 0 := by simp [along,dot,perp]; ring

theorem field_add (u x y : K × K) :
    dot u (x+y) = dot u x + dot u y := by simp [dot];ring

theorem field_sum (u : K × K) (x : Fin j → K × K) :
    dot u (∑ i, x i) = ∑ i, dot u (x i) := by
  suffices ∀ s : Finset (Fin j), dot u (∑ i ∈ s, x i) = ∑ i ∈ s, dot u (x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih => rw [sum_insert hi,field_add,ih,sum_insert hi]

def motion (u : K × K) (A : Fin j → K × K) (t : Fin j → K) :=
  ∑ i, along u (A i) (t i)

theorem field_move (ha : ∀ i, det u (A i) ≠ 0) (t : Fin j → K) :
    dot u (motion u A t) = ∑ i, t i := by
  rw [motion,field_sum]
  exact sum_congr rfl fun i _ => along_head (ha i) _

theorem field_missing (u x : K × K) (A : Fin j → K × K) (t : Fin j → K) (i : Fin j) (z : K) :
    dot (A i) (x+motion u A (Function.update t i z)) = dot (A i) (x+motion u A t) := by
  rw [field_add,field_add,motion,motion,field_sum,field_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst l; rw [along_same,along_same]
  rw [Function.update_of_ne h]

def product (u : K × K) (A : Fin j → K × K) (f : K → ℂ) (g : Fin j → K → ℂ) (x : K × K) :=
  f (dot u x) * ∏ i, g i (dot (A i) x)

variable [Fintype K]

theorem fixed_average (hj : 0 < j) (ha : ∀ i, det u (A i) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : K → ℂ) (x : K × K) :
    ‖𝔼 t, product u A f g (x+motion u A t)‖ ≤ gowersNorm j f := by
  let W (i : Fin j) (t : Fin j → K) := g i (dot (A i) (x+motion u A t))
  have hm (i : Fin j) : MissesBoxCoordinate (W i) i :=
    fun t z => congrArg (g i) (field_missing _ _ _ _ _ _)
  have he := boxTest_cauchySchwarz_of_pos hj (fun t : Fin j → K => f (dot u x + ∑ i, t i)) W
    (fun i _ => hg i _) hm
  rw [one_cubes hj] at he
  cases j with
  | zero => omega
  | succ j =>
    rw [← gowersNorm_pow] at he
    simp only [product,field_add u,field_move ha]
    exact le_of_pow_le_pow_left₀ (by positivity) (gowersNorm_nonneg j _) he

theorem full_average (hj : 0 < j) (ha : ∀ i, det u (A i) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : K → ℂ) :
    ‖∑ x, product u A f g x‖ ≤ (Fintype.card K:ℝ)^2 * gowersNorm j f := by
  let G := product u A f g
  have he : (𝔼 x, G x) = 𝔼 x : K × K, 𝔼 t, G (x + motion u A t) := by
    rw [expect_comm (s := (univ : Finset (K × K)))]
    simp_rw [add_comm _ (motion u A _),expect_translate G]
    exact (Fintype.expect_const _).symm
  have hm : ‖𝔼 x, G x‖ ≤ gowersNorm j f := by
    rw [he]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      ((expect_le_expect (fun x _ => fixed_average hj ha hg f x)).trans_eq (Fintype.expect_const _))
  rw [← card_mul_expect,norm_mul,Complex.norm_natCast,card_univ,Fintype.card_prod,Nat.cast_mul,← sq]
  exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

omit [Fintype K] in
theorem split_twist {v w : K × K} (h : det v w ≠ 0) (z x : K × K) :
    dot z x = det z w / det v w * dot v x + det v z / det v w * dot w x := by
  field_simp
  simp only [det,dot]
  ring

theorem phased_four {A : Fin 3 → K × K} {g : Fin 3 → K → ℂ}
    (ha : ∀ i, det u (A i) ≠ 0) (hn : det (A 0) (A 1) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : K → ℂ) (ψ : AddChar K ℂ) (z : K × K) :
    ‖∑ x, ψ (dot z x) * product u A f g x‖ ≤ (Fintype.card K:ℝ)^2 * gowersNorm 3 f := by
  let c : Fin 3 → K := ![det z (A 1) / det (A 0) (A 1),det (A 0) z / det (A 0) (A 1),0]
  let g' (i : Fin 3) (x : K) := ψ (c i * x) * g i x
  have hg' (i x) : ‖g' i x‖ ≤ 1 := by
    unfold g'
    rw [norm_mul,AddChar.norm_apply,one_mul]
    exact hg _ _
  refine le_trans (le_of_eq ?_) (full_average (by decide : 0 < 3) ha hg' f)
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [split_twist hn z x,AddChar.map_add_eq_mul]
  simp [product,g',c,Fin.prod_univ_succ]
  ring

end Columns

end Plane

end
end
end Complements
