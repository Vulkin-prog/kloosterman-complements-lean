module

public import KloostermanComplements.LinearKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform summable majorant on meshes of step at most one -/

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
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

def cellDrop (u : ℝ) (i : ℕ) :=
  (1+u*i)⁻¹-(1+u*(i+1))⁻¹

theorem drop_eq (hu : 0 < u) (i : ℕ) :
    cellDrop u i = u/((1+u*i)*(1+u*(i+1))) := by
  unfold cellDrop
  field_simp
  ring

theorem drop_sum (hu : 0 < u) : HasSum (cellDrop u) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by rw [drop_eq hu];positivity)]
  have he (n : ℕ) : ∑ i ∈ range n, cellDrop u i = 1-(1+u*n)⁻¹ := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,inv_one,cellDrop]
      using sum_range_sub' (fun i => (1+u*(i:ℝ))⁻¹) n
  have ht : Tendsto (fun n : ℕ => 1+u*n) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (Tendsto.const_mul_atTop hu tendsto_natCast_atTop_atTop)
  simp_rw [he]
  simpa only [sub_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp ht).const_sub 1

def meshDrop (u : ℝ) (h : ℤ) : ℝ := Int.rec (cellDrop u) (cellDrop u) h

theorem majorant_sum (hu : 0 < u) : HasSum (meshDrop u) 2 := by
  simpa only [one_add_one_eq_two] using! (drop_sum hu).int_rec (drop_sum hu)

theorem majorant_nn (hu : 0 < u) (h : ℤ) : 0 ≤ meshDrop u h := by
  cases h <;> simp only [meshDrop,drop_eq hu] <;> positivity

def meshWeight (u : ℝ) (h : ℤ) := u/(1+u* |(h:ℝ)|)^2

theorem mesh_le (hu : 0 < u) (hv : u ≤ 1) (h : ℤ) :
    meshWeight u h ≤ 2*meshDrop u h := by
  have ht (i : ℕ) : 1+u*(i+1) ≤ 2*(1+u*i) := by
    nlinarith [mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) i)]
  cases h with
  | ofNat i =>
    change u/(1+u* |((i:ℤ):ℝ)|)^2 ≤ 2*cellDrop u i
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),drop_eq hu]
    field_simp
    linarith [ht i]
  | negSucc i =>
    change u/(1+u* |(Int.negSucc i:ℝ)|)^2 ≤ 2*cellDrop u i
    rw [Int.cast_negSucc,abs_neg,abs_of_nonneg (by positivity),drop_eq hu]
    push_cast
    field_simp
    nlinarith [mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg hu.le (show 0 ≤ u*i by positivity),sq_nonneg (u*i)]

theorem mesh_cap (hu : 0 < u) (hv : u ≤ 1) (hc : 0 ≤ C) {F : ℤ → ℂ}
    (h : ∀ i, ‖F i‖ ≤ C * meshWeight u i) :
    Summable F ∧ ‖∑' i, F i‖ ≤ 4*C := by
  have he (i : ℤ) : ‖F i‖ ≤ (2*C)*meshDrop u i :=
    (h i).trans ((mul_le_mul_of_nonneg_left (mesh_le hu hv i) hc).trans_eq (by ring))
  have hs := (majorant_sum hu).mul_left (2*C)
  have ha := Summable.of_norm_bounded hs.summable he
  exact ⟨ha,(norm_tsum_le_tsum_norm ha.norm).trans
    ((ha.norm.tsum_le_tsum he hs.summable).trans_eq (hs.tsum_eq.trans (by ring)))⟩

end FourierModel

end
end
end Complements
