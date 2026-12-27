module

public import KloostermanComplements.DrawCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform bound for each nonexceptional triple of indices -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane
variable {K : Type*} [AddCommGroup K] {T R : ℕ} {i j k : Fin R}
variable {H U : ℝ} {ι κ τ : Type*} [Fintype K] [Fintype ι] [Fintype κ] [Fintype τ]

theorem indexed_four [NeZero T]
    (B L : ℤ →+ K) (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ)
    (ha : direction i j k ≠ 0) (hp : 0 < H) (ht : H ≤ T)
    (hu : H ≤ size (redPair (direction i j k))) (hU : 2*R*T ≤ U) (h1 : 1 ≤ U) :
    four X Y Z (fourthEntry (shear T B L) i j k) V ≤
      108*U/(T*H) * 𝔼 y ∈ Plane.axis U, three X Y Z (diff V (L y)) := by
  let W : Draw T → K := packet B L i j k
  let G (y : ℤ) := three X Y Z (diff V (L y))
  have hg (y : ℤ) : 0 ≤ G y := three_nn _ _ _ _
  have tp := hp.trans_le ht
  have up := zero_lt_one.trans_le h1
  have hl (d : Draw T) : label d ∈ Plane.axis (2*T) := Plane.mem_axis.mpr (label_le _)
  have hc : ((Plane.axis (2*T)).card:ℝ) ≤ 6*T := by
    have ht' : (1:ℝ) ≤ T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
    exact (Plane.axis_size (show (1:ℝ) ≤ 2*T by linarith)).trans_eq (by ring)
  have he (d : Draw T) : ∑ e ∈ same label d, three X Y Z (diff V (W e-W d)) ≤
      T*(6*(T/H))*(3*U) * 𝔼 y ∈ Plane.axis U, G y := by
    refine le_trans (le_of_eq ?_) (draw_sum ha hp ht hu (direction_le i j k) hU h1 G hg d)
    refine sum_congr rfl fun e h => ?_
    have hw : W e-W d = L (horizontal (direction i j k) d e) :=
      packet_sub B L _ _ _ (mem_filter.mp h).2
    rw [hw]
  have hs := sum_le_card_nsmul _ _ _ (fun d (_ : d ∈ univ) => he d)
  rw [nsmul_eq_mul,card_univ,draw_size] at hs
  have hn := expect_nonneg (s := Plane.axis U) (fun y _ => hg y)
  have hb := same_four hl W X Y Z V
  rw [draw_size] at hb
  change four X Y Z W V ≤ 108*U/(T*H) * 𝔼 y ∈ Plane.axis U, G y
  rw [fourth_first]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((T:ℝ)^4)^2 by positivity)
  refine (hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp
  ring

end Shifts

end
end
end Complements
