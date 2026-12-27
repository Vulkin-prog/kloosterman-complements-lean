module

public import KloostermanComplements.SmoothDrift
public import BilinearSampling.CubeFunctor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the periodic part by averaging at most one period -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Shifts

variable {q d : ℕ} [NeZero q] [NeZero d] {V : ZMod q → ℂ}
  {W : ZMod d → ℂ} {ε : ℝ}

def reduce (hd : d ∣ q) := (ZMod.castHom hd (ZMod d)).toAddMonoidHom

omit [NeZero q] [NeZero d] in
theorem reduce_nat (hd : d ∣ q) (i : ℕ) : reduce hd i = (i:ZMod d) :=
  map_natCast (ZMod.castHom hd (ZMod d)) i

omit [NeZero q] [NeZero d] in
theorem reduce_surj (hd : d ∣ q) : Function.Surjective (reduce hd) :=
  ZMod.castHom_surjective hd

def mixedWeight (hd : d ∣ q) (V : ZMod q → ℂ) (W : ZMod d → ℂ) (x : ZMod q) :=
  V x * W (reduce hd x)

theorem reduce_average (hd : d ∣ q) (V : ZMod q → ℂ) (W : ZMod d → ℂ) :
    (𝔼 i : ZMod d, 𝔼 x, V x * W (reduce hd x+i)) = (𝔼 x, V x) * (𝔼 t, W t) := by
  rw [expect_comm,expect_mul]
  exact expect_congr rfl fun x _ => by rw [← mul_expect,expect_translate]

theorem reduce_error (hd : d ∣ q) (V : ZMod q → ℂ) (hw : UnitBound W)
    (i : ZMod d) :
    ‖(𝔼 x, mixedWeight hd V W x) - (𝔼 x, V x * W (reduce hd x+i))‖ ≤ d*drift V 1 := by
  rw [← expect_translate (mixedWeight hd V W) (i.val:ZMod q),← expect_sub_distrib]
  have hi : (i.val:ℝ) ≤ d := by exact_mod_cast i.val_lt.le
  refine le_trans ?_ ((drift_multiple V i.val).trans
    (mul_le_mul_of_nonneg_right hi (drift_nn _ _)))
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x _ => ?_)
  rw [mixedWeight,add_comm (i.val:ZMod q),map_add,reduce_nat,ZMod.natCast_zmod_val,
    ← sub_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hw _)

theorem periodic_drift (hd : d ∣ q) (V : ZMod q → ℂ) (hw : UnitBound W) :
    ‖(𝔼 x, mixedWeight hd V W x) - (𝔼 x, V x)*(𝔼 t, W t)‖ ≤ d*drift V 1 := by
  rw [← reduce_average hd]
  have he (z : ℂ) (f : ZMod d → ℂ) : z - (𝔼 i, f i) = (𝔼 i, (z-f i)) := by
    rw [expect_sub_distrib,Fintype.expect_const]
  rw [he]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  exact (expect_le_expect fun i _ => reduce_error hd V hw i).trans_eq (Fintype.expect_const _)

omit [NeZero q] [NeZero d] in
theorem four_mixedWeight (hd : d ∣ q) (V : ZMod q → ℂ) (W : ZMod d → ℂ) (h k : ZMod q) :
    four (mixedWeight hd V W) h k =
      mixedWeight hd (four V h k) (four W (reduce hd h) (reduce hd k)) := by
  funext x
  simp only [four,multiplicativeDerivative,mixedWeight,map_add,star_mul,star_star]
  ring

theorem split_square (hd : d ∣ q) (hv : UnitBound V) (hw : UnitBound W) (h k : ZMod q) :
    ‖squareMean (mixedWeight hd V W) h k -
      squareMean V h k * squareMean W (reduce hd h) (reduce hd k)‖ ≤
      4*d*drift V 1 := by
  change ‖(𝔼 x, four (mixedWeight hd V W) h k x) - _‖ ≤ _
  rw [four_mixedWeight]
  refine (periodic_drift hd _ (four_unit hw _ _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (four_drift hv h k 1) (by positivity : 0 ≤ (d:ℝ))).trans_eq
    (by ring)

end LocalCube

end
end
end Complements
