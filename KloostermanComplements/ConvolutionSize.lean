module

public import KloostermanComplements.HighModel
public import KloostermanComplements.WindowPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A divisor bound for the convolution at a single cyclic point -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Model

open Sampling.Cubes Spectrum Products Insertion Amplification Mellin Filter
open scoped BigOperators ComplexConjugate

variable {p R : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*}

def cell (M N : ℝ) (x : ZMod p) :=
  (dyad M ×ˢ dyad N).filter (fun u => (u.1:ZMod p)*u.2 = x)

omit [NeZero p] in
theorem cell_sum (M N : ℝ) (a b : ℤ → ℂ) (z : ZMod p) :
    convolution p M N a b z = ∑ u ∈ cell M N z, a u.1*b u.2 := by
  rw [cell,sum_filter,sum_product]
  rfl

omit [NeZero p] in
theorem product_cell (hm : 0 < M) (hn : 0 < N) (hp : 4*(M*N) < p)
    {u : ℤ × ℤ} (hu : u ∈ cell M N x) : 0 < u.1 ∧ 0 < u.2 ∧ u.1*u.2 = (x.val:ℤ) := by
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  obtain ⟨h₁,h₂⟩ := mem_product.mp hu
  obtain ⟨h₃,h₄⟩ := mem_dyad.mp h₁
  obtain ⟨h₅,h₆⟩ := mem_dyad.mp h₂
  have ha := hm.trans h₃
  have hb := hn.trans h₅
  have hA : 0 < u.1 := by exact_mod_cast ha
  have hB : 0 < u.2 := by exact_mod_cast hb
  have hw : u.1*u.2 < (p:ℤ) := by
    have hl := mul_le_mul h₄ h₆ hb.le (by positivity)
    exact_mod_cast (show (u.1:ℝ)*u.2 < p by linarith)
  have hc := mul_pos hA hB
  have ht : ((u.1*u.2).toNat:ZMod p) = x := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hc.le,Int.cast_mul,he]
  have hi := congrArg ZMod.val ht
  rw [ZMod.val_cast_of_lt (by omega)] at hi
  exact ⟨hA,hB,by omega⟩

omit [NeZero p] in
theorem cell_size (hm : 0 < M) (hn : 0 < N) (hp : 4*(M*N) < p) (x : ZMod p) :
    (cell M N x).card ≤ x.val.divisors.card := by
  let g (u : ℤ × ℤ) := u.1.toNat
  have hs : (cell M N x).image g ⊆ x.val.divisors := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb,he⟩ := product_cell hm hn hp hu
    have hw : 0 < (x.val:ℤ) := he ▸ mul_pos ha hb
    refine Nat.mem_divisors.mpr ⟨⟨u.2.toNat,?_⟩,by omega⟩
    unfold g
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb.le,he]
  have hi : Set.InjOn g (cell M N x) := by
    intro u hu v hv he
    obtain ⟨ha,_,h₁⟩ := product_cell hm hn hp hu
    obtain ⟨hb,_,h₂⟩ := product_cell hm hn hp hv
    have hf : u.1 = v.1 := by unfold g at he;omega
    refine Prod.ext hf (mul_left_cancel₀ ha.ne' ?_)
    rw [h₁,hf,h₂]
  exact (card_image_of_injOn hi).ge.trans (card_le_card hs)

omit [NeZero p] in
theorem convolution_le (hm : 0 < M) (hn : 0 < N) (hp : 4*(M*N) < p) (hb : 0 ≤ B)
    (h₁ : ∀ i ∈ dyad M, ‖a i‖ ≤ B) (h₂ : ∀ j ∈ dyad N, ‖b j‖ ≤ B) (x : ZMod p) :
    ‖convolution p M N a b x‖ ≤ x.val.divisors.card * B^2 := by
  rw [cell_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => B^2) ?_).trans ?_)
  · intro u hu
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hu).1
    rw [norm_mul,sq]
    exact mul_le_mul (h₁ _ hi) (h₂ _ hj) (norm_nonneg _) hb
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cell_size hm hn hp x)) (by positivity)

end Model

end
end
end Complements
