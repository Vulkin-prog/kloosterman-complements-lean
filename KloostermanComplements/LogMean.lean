module

public import KloostermanComplements.LogTwist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bound for the mean of a pair of logarithmic differences -/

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

theorem jump_drift (V : ZMod p → ℂ) : drift V 1 = jump V / p := by
  rw [drift,Fintype.expect_eq_sum_div_card,ZMod.card]
  rfl

theorem jump_quad (hv : UnitBound V) (h k : ZMod p) :
    jump (four V h k) ≤ 4*jump V := by
  have he := four_drift hv h k 1
  rw [jump_drift,jump_drift,← mul_div_assoc] at he
  exact (div_le_div_iff_of_pos_right (by exact_mod_cast NeZero.pos p : (0:ℝ) < p)).mp he

theorem jump_window (hv : UnitBound V) (hj : jump V ≤ K) :
    Window p (2+K) (fun n => V n) := by
  refine ⟨fun i _ => hv i,?_⟩
  have he : ∑ i ∈ range p, ‖V (↑(i+1:ℕ))-V i‖ = jump V := by
    rw [← Plane.Columns.Grid.val_sum (T := p)]
    simp only [jump,Nat.cast_succ,ZMod.natCast_zmod_val]
  rw [variation,he]
  linarith [hv (0:ℕ),hv (p:ℕ)]

theorem square_sum (hv : Short K V) (h k : ZMod p) (t : ℝ) :
    squareMean (twist t V) h k =
      (∑ i ∈ range p, four V h k i *
        additive (logRatio t (liftStep h) (liftStep k) i)) / p := by
  rw [squareMean,Fintype.expect_eq_sum_div_card,ZMod.card,
    ← Plane.Columns.Grid.val_sum (T := p)]
  refine congrArg (fun w : ℂ => w/p) ?_
  refine sum_congr rfl fun z _ => ?_
  rw [ZMod.natCast_zmod_val]
  exact four_twist hv h k z t

theorem scaled_le (hv : Interior A K V) (ht : 4* |t| *A^3 < p) (h k : ZMod p) :
    4* |t*liftStep h*liftStep k| *A^3 < (p:ℝ)^3 := by
  have ha := zero_lt_one.trans_le hv.scale
  have hp := NeZero.pos p
  have he := mul_le_mul (lift_le h) (lift_le k) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [abs_mul,abs_mul]
  calc
    _ = 4* |t| *A^3 * (|liftStep h| * |liftStep k|) := by ring
    _ ≤ 4* |t| *A^3 * ((p:ℝ)*p) := mul_le_mul_of_nonneg_left he (by positivity)
    _ < p * ((p:ℝ)*p) := mul_lt_mul_of_pos_right ht (by positivity)
    _ = _ := by ring

theorem square_estimate (hv : Interior A K V) (ht : 4* |t| *A^3 < p) (ht' : t ≠ 0)
    (hh : h ≠ 0) (hk : k ≠ 0) :
    ‖squareMean (twist t V) h k‖ ≤
      (9+4*K)*4*p^2 / (|t| * |liftStep h| * |liftStep k|) := by
  let w : ℕ → ℂ := fun i => four V h k i
  have hf (i : ℕ) (hi : i ∈ range p) (hw : w i ≠ 0) :
      Inside A p (liftStep h) (liftStep k) i := by
    have he := inside_square hv (show four V h k ↑i ≠ 0 from hw)
    rwa [ZMod.val_cast_of_lt (mem_range.mp hi)] at he
  have he : t*liftStep h*liftStep k ≠ 0 :=
    mul_ne_zero (mul_ne_zero ht' (lift_nonzero hh)) (lift_nonzero hk)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (NeZero.pos p : 1 ≤ p)
  obtain ⟨d,hd,hs⟩ := decay_tracks hv.scale hp he (scaled_le hv ht h k) hf
  have hu := jump_window (four_unit hv.unit h k)
    ((jump_quad hv.unit h k).trans (mul_le_mul_of_nonneg_left hv.variation
      (by norm_num : (0:ℝ) ≤ 4)))
  rw [square_sum hv.toShort,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (weighted_test hd hu hs) (Nat.cast_nonneg _)).trans_eq ?_
  have hp' := zero_lt_one.trans_le hp
  rw [strength,abs_mul,abs_mul]
  field_simp
  ring

end Mellin

end
end
end Complements
