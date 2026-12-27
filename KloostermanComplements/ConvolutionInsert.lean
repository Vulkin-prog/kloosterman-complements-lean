module

public import KloostermanComplements.VertexWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Insertion of a product convolution into the third cube -/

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

def convolution (p : ℕ) (M N : ℝ) (a b : ℤ → ℂ) (x : ZMod p) :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, if (m:ZMod p)*n = x then a m*b n else 0

theorem conv_test (p : ℕ) [NeZero p] (M N : ℝ) (a b : ℤ → ℂ) (W : ZMod p → ℂ) :
    (∑ x, convolution p M N a b x * W x) =
      ∑ m ∈ dyad M, ∑ n ∈ dyad N, a m*b n*W ((m:ZMod p)*n) := by
  simp only [convolution,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun n _ => by simp [ite_mul]

def splitAverage (M N : ℝ) (a b : ℤ → ℂ) (F : ZMod p → ℂ) (u v : ZMod p) :=
  bilinear M N a b (singletons F u v) (doubles F u v) (last F u v) 0 (-1/2) (-2/3)

theorem insert_convolution [Fact p.Prime] (hp : 5 ≤ p) (hm : 0 < M) (hn : 0 < N)
    (a b : ℤ → ℂ) (F : ZMod p → ℂ) :
    insertAt 3 (convolution p M N a b) F =
      ((M:ℂ)*N/p) * (𝔼 u, 𝔼 v, splitAverage M N a b F u v) := by
  rw [expose_origin,Fintype.expect_eq_sum_div_card,ZMod.card,conv_test]
  simp only [remainder,mul_expect,← expect_sum_comm]
  simp_rw [fold_three hp]
  rw [expect_div,mul_expect]
  refine expect_congr rfl fun u _ => ?_
  rw [expect_div,mul_expect]
  refine expect_congr rfl fun v _ => ?_
  unfold splitAverage bilinear
  have hc : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (mul_ne_zero hc hd)]

def LastBound (p : ℕ) [NeZero p] (M N : ℝ) (a b : ℤ → ℂ) (L T : ℝ) : Prop :=
  ∀ (u v w : ZMod p) (F G H : ZMod p → ℂ),
    u ≠ v → v ≠ w → w ≠ u → UnitBound F → UnitBound G → UnitBound H →
    gowersNorm 2 H ≤ L → ‖bilinear M N a b F G H u v w‖ ≤ T

theorem convolution_bound [Fact p.Prime] (hp : 5 ≤ p) (hm : 0 < M) (hn : 0 < N)
    (he : LastBound p M N a b L T) (hf : UnitBound F) (hu : gowersNorm 2 F ≤ L) :
    ‖insertAt 3 (convolution p M N a b) F‖ ≤ M*N/p * T := by
  obtain ⟨_,h3,h₁,h₂,h₃⟩ := slopes hp
  rw [insert_convolution hp hm hn,norm_mul,norm_div,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hm,abs_of_pos hn,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun u _ => ?_).trans_eq (Fintype.expect_const _))
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun v _ => ?_).trans_eq (Fintype.expect_const _))
  exact he _ _ _ _ _ _ h₁ h₂ h₃ (singletons_unit hf u v) (doubles_unit hf u v)
    (last_unit hf u v) ((last_norm h3 F u v).trans_le hu)

theorem convolution_comm (p : ℕ) (M N : ℝ) (a b : ℤ → ℂ) :
    convolution p M N a b = convolution p N M b a := by
  funext x
  rw [convolution,convolution,sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by
    rw [mul_comm (m:ZMod p),mul_comm (a m)]

theorem bilinear_last [Fact p.Prime] (hp : Modulus p M N C S)
    (hs : 10^10 ≤ S) (hc : 10*C ≤ S) (hm : S^5794174 ≤ M)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (hb : ∀ i ∈ dyad N, ‖b i‖ ≤ 1)
    (hy : 0 < Y) (he : Y^4 = S) :
    LastBound p M N a b (1/S^1487073) (bilinearCost C/Y) := by
  intro u v w F G H h₁ h₂ h₃ hf hg hh hu
  exact finite_bilinear hp hs hc hm ha hb hf hg hh h₁ h₂ h₃
    ((min_le_right _ _).trans ((min_le_right _ _).trans hu)) hy he

end Insertion

end
end
end Complements
