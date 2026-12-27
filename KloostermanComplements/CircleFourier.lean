module

public import KloostermanComplements.QuantitativeFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ordinary Fourier transform on the chosen representatives of a cycle -/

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

open Sampling.Arc (count coef mode mass mode_norm)

def circle (F : ZMod p → ℂ) (ξ : ℝ) :=
  ∑ x, F x * additive (-ξ*x.val)

theorem wave_star (x y : ZMod p) :
    star (Spectrum.wave y x) = additive (-frac y*x.val) := by
  have he := wave_frac y x.val
  rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [he,neg_mul,mul_comm (frac y)]
  exact (FreeNumerator.phase_neg _).symm

theorem mode_formula (x y : ZMod p) : mode y x = additive (-frac y*x.val) := by
  rw [← wave_star,Sampling.Arc.mode,Spectrum.wave,mul_comm y,AddChar.map_neg_eq_conj]
  rfl

theorem cycle_sample (F : ZMod p → ℂ) (y : ZMod p) :
    ft F y = circle F (frac y) / (p:ℂ) := by
  rw [ft,Fintype.expect_eq_sum_div_card,ZMod.card]
  exact congrArg (· / (p:ℂ)) (sum_congr rfl fun x _ => by rw [wave_star])

theorem circle_sub (F G : ZMod p → ℂ) (ξ : ℝ) :
    circle (F-G) ξ = circle F ξ - circle G ξ := by
  simp only [circle,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem circle_input (hu : 0 < U) (hv : 0 < V) (hp : 4*(U*V) < p)
    (a b : ℤ → ℂ) (ξ : ℝ) :
    circle (convolution p U V a b) ξ = transformInput (input U V a b) ξ := by
  rw [circle,conv_test,transformInput,input]
  simp only [sum_product]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  have h : (m,n) ∈ Model.cell U V ((m:ZMod p)*(n:ZMod p)) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hm,hn⟩,rfl⟩
  obtain ⟨ha,hb,he⟩ := Model.product_cell hu hv hp h
  dsimp only at ha hb he
  have he' : ((m:ZMod p)*(n:ZMod p)).val = m.toNat*n.toNat := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le,he]
  rw [he']

theorem circle_model (p R : ℕ) [NeZero p] (X T : ℝ) (W Ψ : ℝ → ℂ) (Y : Series ι) (ξ : ℝ) :
    circle (fun x : ZMod p => smooth Y R X T W Ψ x.val) ξ =
      modelTransform p R X T W Ψ Y ξ :=
  FreeNumerator.sum_val p fun n => smooth Y R X T W Ψ n * additive (-ξ*n)

end FourierModel

end
end
end Complements
