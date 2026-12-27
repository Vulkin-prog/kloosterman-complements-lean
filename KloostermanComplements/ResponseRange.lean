module

public import KloostermanComplements.CentralFraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Return from integer displacements to the support of the finite model -/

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

variable {Y : Series ι} {ν : ι} {P : ℕ → ℂ}

variable {s v₀ : RationalPoint}

theorem kernel_in_fractions (R z w : ℕ) :
    Model.kernel R z w = ∑ s ∈ fractions R, additive (rationalPoint s * (z-w:ℝ)) := by
  rw [Model.kernel,fractions,sum_sigma]
  refine sum_congr rfl fun q hq => ?_
  have : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
  refine sum_congr rfl fun i _ => ?_
  have he (n : ℕ) : FreeNumerator.ch q ((n*i:ℕ):ZMod q) =
      additive (((i:ℝ)/q)*n) := by
    rw [FreeNumerator.ch_std,← Int.cast_natCast,additive_iff_char]
    push_cast
    congr 1
    ring
  rw [he,he,rationalPoint,mul_sub]
  exact (FreeNumerator.phase_sub _ _).symm

omit [NeZero p] in
theorem response_eq_range (b₁ : Parameters X T B C g₀ Ψ) (hp : 4000*X ≤ p)
    (θ : ℝ) (w : ℕ) :
    response g₀ Ψ X T θ w =
      ∑ n ∈ range p, signal g₀ Ψ X T w θ ((w:ℤ)-n) := by
  rw [response,tsum_eq_sum (s := (range p).image (fun n : ℕ => (w:ℤ)-n))]
  · rw [sum_image]
    intro i _ j _ he
    dsimp at he
    omega
  intro h hh
  rw [signal,direct]
  suffices Ψ (((w:ℝ)-h)/X) = 0 by rw [this,zero_mul,zero_mul]
  by_contra hn
  obtain ⟨hl,hu⟩ := b₁.inside hn
  have ht : 0 ≤ (w:ℤ)-h := by
    exact_mod_cast (show 0 ≤ (w:ℝ)-h by linarith [b₁.xpos])
  have ht' : (w:ℤ)-h < (p:ℤ) := by
    exact_mod_cast (show (w:ℝ)-h < p by linarith [b₁.xpos])
  exact hh (mem_image.mpr ⟨((w:ℤ)-h).toNat,mem_range.mpr (by omega),by omega⟩)

theorem atom_phase (hw : WindowTest w₀) (ht : 0 < T) (X ξ α : ℝ)
    (Ψ : ℝ → ℂ) (A : ℂ) (n w : ℕ) :
    Ψ (n/X) * (A / (w:ℂ) * additive (α * ((n:ℝ)-w)) *
      arch T w₀ (log n - log w)) * additive (-ξ*n) =
    A * additive (-ξ*w) * signal (𝓕 w₀) Ψ X T w (ξ-α) ((w:ℤ)-n) := by
  rw [hw.kernel ht,signal,direct,angle,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    sub_sub_cancel,show -T * (log n - log w) = T * (log w - log n) by ring]
  push_cast
  have he : additive (α * ((n:ℝ)-w)) * additive (-ξ*n) =
      additive (-ξ*w) * additive ((ξ-α)*((w:ℝ)-n)) := by
    rw [← additive_add,← additive_add]
    congr 1
    ring
  calc
    _ = Ψ (n/X) * (A / (w:ℂ)) * (T * 𝓕 w₀ (T * (log w - log n))) *
        (additive (α * ((n:ℝ)-w)) * additive (-ξ*n)) := by ring
    _ = _ := by rw [he]; ring

end FourierModel

end
end
end Complements
