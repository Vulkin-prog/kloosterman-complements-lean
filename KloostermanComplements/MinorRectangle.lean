module

public import KloostermanComplements.MinorSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bilinear cancellation away from the reduced fractions of bounded denominator -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open PrimeVariance PrimeVariance.Height

def rectangle (U V ξ : ℝ) (c e : ℕ → ℂ) :=
  ∑ i ∈ slab U, ∑ j ∈ slab V, c i * e j * additive (ξ*i*j)

theorem rectangle_cauchy (U V ξ : ℝ) (c e : ℕ → ℂ) :
    ‖rectangle U V ξ c e‖^2 ≤
      (∑ j ∈ slab V, ‖e j‖^2) * ∑ j ∈ slab V, ‖inner (slab U) c ξ j‖^2 := by
  have he : rectangle U V ξ c e = ∑ j ∈ slab V, e j * inner (slab U) c ξ j := by
    rw [rectangle,sum_comm]
    exact sum_congr rfl fun j _ => by
      rw [inner,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem slab_energy (hu : 0 ≤ U) (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) :
    (∑ i ∈ slab U, ‖c i‖^2) ≤ 2*U*A^2 := by
  refine (sum_le_sum (s := slab U) (fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (slab_size hu) (sq_nonneg _)

theorem rectangle_price (hr : 0 < R) (hu : 0 ≤ U) (hv : 0 ≤ V) (hq : (q:ℝ) ≤ 5*V)
    (A B : ℝ) :
    2*V*B^2 * (Real.exp (2*π)^2 * (q * (12*(U/R))) * (2*U*A^2)) ≤
      (16*Real.exp (2*π)*U*V/√R*A*B)^2 := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq
      (show 0 ≤ 12*(U/R) by positivity)) (sq_nonneg (Real.exp (2*π))))
        (show 0 ≤ 2*U*A^2 by positivity)) (show 0 ≤ 2*V*B^2 by positivity)).trans ?_
  calc
    _ = 240*(Real.exp (2*π)^2*U^2*V^2*A^2*B^2/R) := by ring
    _ ≤ 256*(Real.exp (2*π)^2*U^2*V^2*A^2*B^2/R) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,div_pow,sq_sqrt (by positivity)]
      ring

theorem Minor.rectangle_bound (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : U ≤ V) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) (he : ∀ j ∈ slab V, ‖e j‖ ≤ B) :
    ‖rectangle U V ξ c e‖ ≤ 16*Real.exp (2*π)*U*V/√R*A*B := by
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hu' := zero_lt_one.trans_le (hr'.trans hu)
  have hv' := hu'.trans_le hv
  let q := ⌈4*V⌉₊
  have hq : 4*V ≤ q := Nat.le_ceil _
  have hq' : (q:ℝ) ≤ 5*V :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*V)).le.trans (by linarith)
  have hs : slab V ⊆ range q := by
    intro i hi
    have := (slab_block hv'.le _ hi).2
    exact mem_range.mpr (by exact_mod_cast (show (i:ℝ) < q by linarith))
  apply le_of_sq_le_sq _ (by positivity)
  refine (rectangle_cauchy U V ξ c e).trans (le_trans ?_ (rectangle_price hr hu'.le hv'.le hq' A B))
  refine mul_le_mul (slab_energy hv'.le he) ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  exact (hξ.sieve hr hu hv hq (slab_block hu'.le) c).trans
    (mul_le_mul_of_nonneg_left (slab_energy hu'.le hc) (by positivity))

end FourierModel

end
end
end Complements
