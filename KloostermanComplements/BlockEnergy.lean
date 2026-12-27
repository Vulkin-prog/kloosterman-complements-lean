module

public import KloostermanComplements.ContinuousSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform hybrid estimates for coefficients on rescaled dyadic intervals -/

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
open Plane MeasureTheory
variable {q d l r i j g k w z : ℕ} {f : Frequency} {s : Band}
  {W Ψ : ℝ → ℂ} {t u v : ℝ}

open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height
variable {L D : ℝ} {J : ℕ} {I : Finset ℕ}
variable {c e : ℕ → ℂ}

def inverseFrequency (f : Frequency) : Frequency :=
  ⟨f.modulus,f.positive,f.character⁻¹,f.primitive.inv⟩

theorem inverse_value (f : Frequency) (i : ℕ) :
    (inverseFrequency f).value i = conj (f.value i) := by
  let χ := f.character
  let x : ZMod f.modulus := i
  change χ⁻¹ x = conj (χ x)
  by_cases hu : IsUnit x
  · have hn : ‖χ x‖ = 1 := χ.unit_norm_eq_one hu.unit
    have hc : χ x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    apply mul_left_cancel₀ hc
    rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply hu,
      Complex.mul_conj',hn]
    simp
  rw [χ.map_nonunit hu,(χ⁻¹).map_nonunit hu,map_zero]

theorem sum_inverse (R : ℕ) (H : Frequency → ℝ) :
    ∑ f ∈ pool R, H (inverseFrequency f) = ∑ f ∈ pool R, H f := by
  have he (f : Frequency) : inverseFrequency (inverseFrequency f) = f := by
    obtain ⟨d,h,c,hc⟩ := f
    unfold inverseFrequency
    dsimp only
    congr 1
    exact inv_inv c
  have hm (f : Frequency) (hf : f ∈ pool R) : inverseFrequency f ∈ pool R :=
    mem_pool.mpr ((mem_pool (f := f)).mp hf)
  exact sum_nbij' inverseFrequency inverseFrequency hm hm (fun _ _ => he _) (fun _ _ => he _)
    (fun _ _ => rfl)

def slab (L : ℝ) := Ioc ⌊L⌋₊ ⌊2*L⌋₊

theorem mem_slab (hl : 0 ≤ L) : i ∈ slab L ↔ L < i ∧ (i:ℝ) ≤ 2*L := by
  rw [slab,mem_Ioc,Nat.le_floor_iff (by positivity),Nat.floor_lt hl]

theorem slab_block (hl : 0 ≤ L) : Block (slab L) L :=
  fun _ h => (mem_slab hl).mp h

theorem slab_size (hl : 0 ≤ L) : ((slab L).card:ℝ) ≤ 2*L := by
  rw [slab,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le (by positivity))

def ratio (c : ℕ → ℂ) (i : ℕ) := c i / i

theorem ratio_energy (hl : 0 < L) (hb : 0 ≤ B)
    (hc : ∀ i ∈ slab L, ‖c i‖ ≤ B) :
    (∑ i ∈ slab L, ‖ratio c i‖^2) ≤ 2 * L * (B/L)^2 := by
  calc
    _ ≤ ∑ _ ∈ slab L, (B/L)^2 := by
      refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [ratio,norm_div,Complex.norm_natCast]
      exact div_le_div₀ hb (hc i hi) hl (slab_block hl.le i hi).1.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (slab_size hl.le) (sq_nonneg _)

theorem normalized_hybrid (hl : 0 < L) (hr : 0 < R)
    (ht : 1 ≤ T) (hL : (R:ℝ)^2*T ≤ L) (hb : 0 ≤ B)
    (hc : ∀ i ∈ slab L, ‖c i‖ ≤ B) :
    (∑ f ∈ pool R, energy (slab L) (ratio c) (inverseFrequency f) T) ≤
      4 * hybridConstant * B^2 := by
  rw [sum_inverse R (fun f => energy (slab L) (ratio c) f T)]
  refine (hybrid (slab_block hl.le) hl hr ht hL (ratio c)).trans ?_
  have := hybridConstant_pos
  refine (mul_le_mul_of_nonneg_left (ratio_energy hl hb hc)
    (show 0 ≤ 2*hybridConstant*L by positivity)).trans_eq ?_
  field_simp
  ring

end Model

end
end
end Complements
