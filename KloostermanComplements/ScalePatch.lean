module

public import KloostermanComplements.DivisiblePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact compression of the support and change of the ambient period -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace LocalCube

open Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Sampling.Arc

variable {l m p n : ℕ} [NeZero l] [NeZero m] [NeZero p] {x : ℤ}
  {F : (Fin 3 → Bool) → ℤ → ℂ} {B : ℝ}

theorem padded_val {f : ℤ → ℂ} (hn : 2*n ≤ p) (x : ZMod p) :
    padded p n f x = if x.val < n then f x.val else 0 := by
  by_cases hx : x.val < n
  · have he := padded_at (p := p) (f := f) hn (x := (x.val:ℤ)) (by rw [mem_block];omega)
    rw [ite_eq_left hx]
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using he
  rw [ite_eq_right hx]
  apply imageExtension_eq_zero
  rintro ⟨i,hi,rfl⟩
  rw [mem_coe,mem_block] at hi
  have he : embed p i = (i.toNat : ZMod p) := by
    rw [embed_int,← Int.cast_natCast,Int.toNat_of_nonneg hi.1]
  rw [he,ZMod.val_cast_of_lt (by omega)] at hx
  omega

theorem compress (f : ℤ → ℂ) (hn : 2*n ≤ m) :
    (fun x => padded (l*m) (l*n) f (inclusion l m x)) =
      padded m n (fun i => f (l*i)) := by
  have hl := NeZero.pos l
  have hL : 2*(l*n) ≤ l*m := by
    rw [mul_left_comm];exact Nat.mul_le_mul_left _ hn
  funext x
  rw [padded_val hL,inclusion_val,padded_val hn]
  simp only [mul_lt_mul_iff_right₀ hl,Nat.cast_mul]

theorem change_group (hp : 2*n ≤ p) (hm : 2*n ≤ m) (F : (Fin 3 → Bool) → ℤ → ℂ) :
    ‖mixedGowersMoment 3 (fun ω => padded p n (F ω))‖ =
      ((m:ℝ)/p)^4 * ‖mixedGowersMoment 3 (fun ω => padded m n (F ω))‖ := by
  have hu : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have hv : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  unfold padded
  rw [mixedGowersMoment_imageExtension (reflects hp 0),
    mixedGowersMoment_imageExtension (reflects hm 0),ZMod.card,ZMod.card,
    norm_div,norm_div,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  change _ / (p:ℝ)^4 = _ * (_ / (m:ℝ)^4)
  field_simp

theorem change_multiple (hp : 2*(l*n) ≤ p) (hm : 2*n ≤ m)
    (hs : ∀ i ∈ block 0 (l*n), ¬ (l:ℤ) ∣ i → F (corner 3) i = 0)
    (hB : 0 ≤ B)
    (hf : ∀ ω, ω ≠ corner 3 → ∀ i ∈ block 0 (l*n), ‖F ω i‖ ≤ B) :
    ‖mixedGowersMoment 3 (fun ω => padded p (l*n) (F ω))‖ ≤
      ((l:ℝ)*m/p)^4 * (1/l) *
        (gowersNorm 3 (padded m n (fun i => F (corner 3) (l*i))) * B^7) := by
  have hl : 2*(l*n) ≤ l*m := by
    rw [mul_left_comm];exact Nat.mul_le_mul_left _ hm
  have he := subgroup_bound (j := 2) (F := fun ω => padded (l*m) (l*n) (F ω))
    (inclusion_injective l m) (supported_multiple hs) hB
    (fun ω hω => padded_norm hl hB (hf ω hω))
  rw [change_group hp hl,Nat.cast_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hu : (0:ℝ) < l := Nat.cast_pos.mpr (NeZero.pos _)
  have hv : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  rw [ZMod.card,ZMod.card,Nat.cast_mul,
    show (m:ℝ)/(l*m) = 1/l by field_simp,compress _ hm] at he
  exact he

end LocalCube

end
end
end Complements
