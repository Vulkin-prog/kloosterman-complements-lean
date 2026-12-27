module

public import KloostermanComplements.ProductPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unnormalized Fourier transform of the input and its product cutoffs -/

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
variable {Y : Series ι} {u : ι} {P : ℕ → ℂ}

def partialFourier (Y : Series ι) (ξ : ℝ) (w : ℕ) :=
  ∑ i ∈ Y.support, if Y.place i ≤ w then
    Y.amount i * additive (-ξ*Y.place i) else 0

def transformInput (Y : Series ι) (ξ : ℝ) :=
  ∑ i ∈ Y.support, Y.amount i * additive (-ξ*Y.place i)

def weightedInput (Y : Series ι) (ξ : ℝ) (P : ℕ → ℂ) :=
  ∑ i ∈ Y.support, Y.amount i * additive (-ξ*Y.place i) * P (Y.place i)

def sourceBand (X : ℝ) := Ioc ⌊X⌋₊ ⌊4*X⌋₊

theorem mem_sourceBand (hx : 0 ≤ X) : i ∈ sourceBand X ↔ X < i ∧ (i:ℝ) ≤ 4*X := by
  rw [sourceBand,mem_Ioc,Nat.le_floor_iff (by positivity),Nat.floor_lt hx]

structure Source (Y : Series ι) (X A : ℝ) : Prop where
  positive : 1 ≤ X
  bounded : 0 ≤ A
  supported : ∀ i ∈ Y.support, Y.place i ∈ sourceBand X
  total : ∑ i ∈ Y.support, ‖Y.amount i‖ ≤ A*X

theorem position_range (hu : 1 ≤ U) (hv : 1 ≤ V)
    {i : ℤ × ℤ} (hi : i ∈ dyad U ×ˢ dyad V) :
    i.1.toNat*i.2.toNat ∈ sourceBand (U*V) := by
  have ha := zero_lt_one.trans_le hu
  have hb := zero_lt_one.trans_le hv
  obtain ⟨hl,hr⟩ := mem_product.mp hi
  rw [mem_sourceBand (mul_nonneg ha.le hb.le),Nat.cast_mul,← Int.cast_natCast i.1.toNat,
    ← Int.cast_natCast i.2.toNat,Int.toNat_of_nonneg (dyad_positive ha.le hl).le,
    Int.toNat_of_nonneg (dyad_positive hb.le hr).le]
  obtain ⟨h₁,h₂⟩ := mem_dyad.mp hl
  obtain ⟨h₃,h₄⟩ := mem_dyad.mp hr
  exact ⟨(mul_lt_mul_of_pos_right h₁ hb).trans (mul_lt_mul_of_pos_left h₃ (ha.trans h₁)),
    (mul_le_mul h₂ h₄ (hb.trans h₃).le (by positivity)).trans_eq (by ring)⟩

theorem input_total (hu : 0 ≤ U) (hv : 0 ≤ V) (hB : 0 ≤ B)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ B) (hb : ∀ j ∈ dyad V, ‖b j‖ ≤ B) :
    ∑ i ∈ (input U V a b).support, ‖(input U V a b).amount i‖ ≤ 4*B^2*(U*V) := by
  simp only [input,sum_product,dyad_sum_nat hu,dyad_sum_nat hv,norm_mul]
  calc
    _ ≤ ∑ _ ∈ slab U, ∑ _ ∈ slab V, B*B := by
      exact sum_le_sum fun _ hi => sum_le_sum fun _ hj => mul_le_mul
        (ha _ ((nat_dyad hu).mpr hi)) (hb _ ((nat_dyad hv).mpr hj)) (norm_nonneg _) hB
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact (mul_le_mul (slab_size hu)
        (mul_le_mul_of_nonneg_right (slab_size hv) (by positivity : 0 ≤ B*B))
          (by positivity) (by positivity)).trans_eq (by ring)

theorem input_source (hu : 1 ≤ U) (hv : 1 ≤ V) (hB : 0 ≤ B)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ B) (hb : ∀ j ∈ dyad V, ‖b j‖ ≤ B) :
    Source (input U V a b) (U*V) (4*B^2) :=
  ⟨one_le_mul_of_one_le_of_one_le hu hv,by positivity,fun _ h => position_range hu hv h,
    input_total (zero_le_one.trans hu) (zero_le_one.trans hv) hB ha hb⟩

theorem partial_input (hu : 0 ≤ U) (hv : 0 ≤ V) (a b : ℤ → ℂ) (ξ : ℝ) (w : ℕ) :
    partialFourier (input U V a b) ξ w =
      partialRectangle U V (-ξ) (fun i => a i) (fun i => b i) w := by
  simp only [partialFourier,input,sum_product,dyad_sum_nat hu,dyad_sum_nat hv,
    Int.toNat_natCast,partialRectangle,Nat.cast_mul,mul_assoc]

end FourierModel

end
end
end Complements
