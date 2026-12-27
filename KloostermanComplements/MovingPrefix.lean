module

public import KloostermanComplements.MinorRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier expansion of intervals whose endpoints can depend on the other variable -/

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
open Sampling.Arc

omit [NeZero p] in
theorem prefix_count (hl : l ≤ p) (hj : j < p) :
    count (0:ZMod p) l j = if j < l then 1 else 0 := by
  rw [count]
  have he (k : ℕ) (hk : k ∈ range l) : (0:ZMod p)+k = j ↔ k = j := by
    rw [zero_add]
    constructor
    · intro h
      simpa only [ZMod.val_cast_of_lt ((mem_range.mp hk).trans_le hl),ZMod.val_cast_of_lt hj]
        using congrArg ZMod.val h
    · exact fun h => by rw [h]
  trans ∑ k ∈ range l, if k = j then (1:ℂ) else 0
  · exact sum_congr rfl fun k hk => by simp only [he k hk]
  simp

def prefixSum (U V ξ : ℝ) (c e : ℕ → ℂ) (l : ℕ → ℕ) :=
  ∑ i ∈ slab U, ∑ j ∈ slab V, if j < l i then c i * e j * additive (ξ*i*j) else 0

def leftPrefix (c : ℕ → ℂ) (l : ℕ → ℕ) (x : ZMod p) (i : ℕ) :=
  c i * coef 0 (l i) x

def rightPrefix (e : ℕ → ℂ) (x : ZMod p) (j : ℕ) :=
  e j * mode x j

theorem prefix_sum {l : ℕ → ℕ} (hl : ∀ i ∈ slab U, l i ≤ p)
    (hj : ∀ j ∈ slab V, j < p) (c e : ℕ → ℂ) (ξ : ℝ) :
    prefixSum U V ξ c e l = ∑ x : ZMod p, rectangle U V ξ (leftPrefix c l x)
      (rightPrefix e x) := by
  unfold prefixSum rectangle
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj' => ?_
  calc
    _ = count (0:ZMod p) (l i) j * (c i * e j * additive (ξ*i*j)) := by
      rw [prefix_count (hl i hi) (hj j hj'),ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [Sampling.Arc.inversion,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold leftPrefix rightPrefix;ring

theorem leftPrefix_bound {l : ℕ → ℕ} (hl : ∀ i ∈ slab U, l i ≤ p)
    (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) (ha : 0 ≤ A) (x : ZMod p) (hi : i ∈ slab U) :
    ‖leftPrefix c l x i‖ ≤ A * FreeNumerator.Cut.weight x := by
  rw [leftPrefix,norm_mul]
  exact mul_le_mul (hc _ hi) (coef_le _ (hl _ hi) _) (norm_nonneg _) ha

theorem rightPrefix_bound (he : ∀ j ∈ slab V, ‖e j‖ ≤ B) (x : ZMod p) (hj : j ∈ slab V) :
    ‖rightPrefix e x j‖ ≤ B := by
  rw [rightPrefix,norm_mul,mode_norm,mul_one]
  exact he _ hj

def truncationCost (p R : ℕ) (X A B : ℝ) :=
  16*Real.exp (2*π)*X/√R*A*B*fee p

theorem Minor.moving_prefix (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : U ≤ V) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) (he : ∀ j ∈ slab V, ‖e j‖ ≤ B)
    {l : ℕ → ℕ} (hl : ∀ i ∈ slab U, l i ≤ p) (hj : ∀ j ∈ slab V, j < p) :
    ‖prefixSum U V ξ c e l‖ ≤ truncationCost p R (U*V) A B := by
  have hu' := (Nat.cast_nonneg _).trans hu
  have hv' := hu'.trans hv
  rw [prefix_sum hl hj,truncationCost]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (FreeNumerator.Cut.weight_sum p) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hw : 0 ≤ FreeNumerator.Cut.weight x :=
    (norm_nonneg _).trans (coef_le 0 (Nat.zero_le p) x)
  exact (hξ.rectangle_bound hr hu hv (mul_nonneg ha hw) hb
    (fun _ hi => leftPrefix_bound hl hc ha x hi)
      (fun _ hj => rightPrefix_bound he x hj)).trans_eq (by ring)

end FourierModel

end
end
end Complements
