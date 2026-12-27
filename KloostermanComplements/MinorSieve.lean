module

public import KloostermanComplements.MinorCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bilinear minor-arc estimate on a full rectangle via cells -/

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

theorem Minor.multiplicity (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : U ≤ V) (hq : 4*V ≤ q) (hi : Block I U) (l : ℕ) :
    ((PrimeVariance.Height.bucket I (binNumber q (orbit ξ)) l).card:ℝ) ≤ 12*(U/R) := by
  have hp : (0:ℝ) < R := by positivity
  have hq' : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q:ℝ))
  exact hξ.cell hr hu hv hq (fun _ h => hi _ (mem_filter.mp h).1)
    fun _ hi _ hj => coincidence hq' ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem constant_sieve (hi : (I.card:ℝ) ≤ C) :
    SieveBound (univ : Finset Unit) I (fun _ _ => 1) C := by
  intro c
  simp only [mul_one,Fintype.sum_unique]
  have hc := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => ‖c i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hc.trans (mul_le_mul_of_nonneg_right hi (sum_nonneg fun _ _ => sq_nonneg _)))

theorem orbit_phase (ξ : ℝ) (i j : ℕ) :
    additive (j*orbit ξ i) = additive (ξ*(i:ℝ)*j) := by
  rw [← additive_period (j*orbit ξ i) ((j:ℤ)*⌊i*ξ⌋)]
  unfold orbit Int.fract
  push_cast
  congr 1
  ring

def inner (I : Finset ℕ) (c : ℕ → ℂ) (ξ : ℝ) (j : ℕ) :=
  ∑ i ∈ I, c i * additive (ξ*i*j)

theorem Minor.sieve (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : U ≤ V) (hq : 4*V ≤ q) (hi : Block I U) (c : ℕ → ℂ) :
    (∑ j ∈ range q, ‖inner I c ξ j‖^2) ≤
      Real.exp (2*π)^2 * (q * (12*(U/R))) * ∑ i ∈ I, ‖c i‖^2 := by
  have hp : (0:ℝ) < R := by positivity
  have hq' : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q:ℝ))
  have hu' := hp.trans_le hu
  have h := cell_sieve (s := I) (β := orbit ξ) hq' (by positivity : 0 ≤ 12*(U/R))
    (fun _ _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    (fun j _ => constant_sieve (hξ.multiplicity hr hu hv hq hi j)) c
  rw [sum_product] at h
  simp only [Fintype.sum_unique,one_mul] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun j _ => ?_
  change _ = ‖∑ i ∈ I, c i * additive (j*orbit ξ i)‖^2
  simp only [inner,orbit_phase]

end FourierModel

end
end
end Complements
