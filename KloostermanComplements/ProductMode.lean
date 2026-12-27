module

public import KloostermanComplements.ProductCount
public import KloostermanComplements.WindowDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Fourier mode along all nonzero product increments -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}

theorem dyad_lower (hm : 2 ≤ M) : M/2 ≤ (dyad M).card := by
  have ht : ⌊M⌋ ≤ ⌊2*M⌋ := Int.floor_mono (by linarith)
  rw [dyad,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  linarith [Int.floor_le M,Int.lt_floor_add_one (2*M)]

theorem dyad_live (hm : 2 ≤ M) : (dyad M).Nonempty :=
  card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by linarith) (dyad_lower hm)))

theorem axis_live (hu : 1 ≤ U) : (Plane.axis U).Nonempty :=
  card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by linarith) (axis_lower hu)))

theorem product_mode [Fact p.Prime] (hp : Modulus p M N C S) (hθ : θ ≠ 0)
    (g : ZMod p → ℂ) (ξ : ZMod p) :
    ∑ i ∈ (Plane.axis (2*N)).erase 0, ∑ m ∈ dyad M,
      ‖ft (derivative g (θ*(i:ZMod p)) m) ξ‖^2 ≤
        48*C^2*S*(M*N)*gowersNorm 2 g ^ 4 := by
  have hc := zero_lt_one.trans_le hp.hc
  have hs := zero_lt_one.trans_le hp.scale.one
  let G (y : ZMod p) := ‖ft (deltaPlus g y) ξ‖^2
  have he := weighted_fiber (s := rectangle M N) (f := residue θ) (fun _ _ => mem_univ _)
    G (fun _ => sq_nonneg _) (fun y _ => product_count hp hθ y)
  simp only [rectangle,sum_product,G,residue,times,Int.cast_mul,← mul_assoc] at he
  refine he.trans ?_
  have hi := (full_mode g ξ).trans (mul_le_mul_of_nonneg_right hp.upper (by positivity))
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)

theorem bad_le (hw : UnitBound W) : badMass M N Z Q W ≤ 1 :=
  le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (common p M N Z Q))
    (fun _ _ _ => sq_nonneg _)) (mass hw)

theorem product_common [Fact p.Prime] (hp : Modulus p M N C S) (hθ : θ ≠ 0)
    (hz : 1 ≤ Z) (hq : 1 ≤ Q) (hl : Q*Z^37 < p) (g : ZMod p → ℂ) :
    ∑ i ∈ (Plane.axis (2*N)).erase 0, ∑ m ∈ dyad M,
      badMass M N Z Q (derivative g (θ*(i:ZMod p)) m) ≤
        288*C^3*S*Q^2*Z^78*(M*N)*gowersNorm 2 g ^ 4 := by
  have hm : 0 < M := by linarith [hp.hm]
  have hn := hm.trans_le hp.mn
  have hc := zero_lt_one.trans_le hp.hc
  have hs := zero_lt_one.trans_le hp.scale.one
  let F (i m : ℤ) (ξ : ZMod p) := ‖ft (derivative g (θ*(i:ZMod p)) m) ξ‖^2
  have he (i : ℤ) : (∑ m ∈ dyad M, badMass M N Z Q (derivative g (θ*(i:ZMod p)) m)) =
      ∑ ξ ∈ common p M N Z Q, ∑ m ∈ dyad M, F i m ξ := sum_comm
  simp_rw [he]
  rw [sum_comm]
  have hi := sum_le_card_nsmul (common p M N Z Q) (fun ξ =>
    ∑ i ∈ (Plane.axis (2*N)).erase 0, ∑ m ∈ dyad M, F i m ξ) _ (fun ξ _ => product_mode hp hθ g ξ)
  rw [nsmul_eq_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right (common_count hm hn hp.hc hz hq hp.upper hl)
    (by positivity)).trans_eq (by ring))

end Products

end
end
end Complements
