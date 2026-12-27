module

public import KloostermanComplements.PositiveGrid
public import KloostermanComplements.ThreeShifts
public import KloostermanComplements.CircleError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized Fourier coefficients on a cyclic group -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]

def wave (ξ x : ZMod p) : ℂ := ZMod.stdAddChar (x*ξ)

def ft (V : ZMod p → ℂ) (ξ : ZMod p) := 𝔼 x, V x * star (wave ξ x)

theorem wave_norm (ξ x : ZMod p) : ‖wave ξ x‖ = 1 := AddChar.norm_apply _ _

theorem wave_comm (ξ x : ZMod p) : wave ξ x = wave x ξ := by unfold wave;rw [mul_comm]

theorem wave_zero (x : ZMod p) : wave 0 x = 1 := by simp [wave]

theorem wave_add (ξ η x : ZMod p) : wave (ξ+η) x = wave ξ x * wave η x := by
  rw [wave,wave,wave,mul_add,AddChar.map_add_eq_mul]

theorem wave_shift (ξ x y : ZMod p) : wave ξ (x+y) = wave ξ x * wave ξ y := by
  rw [wave,wave,wave,add_mul,AddChar.map_add_eq_mul]

theorem wave_neg (ξ x : ZMod p) : wave (-ξ) x = star (wave ξ x) := by
  rw [wave,wave,mul_neg,AddChar.map_neg_eq_conj]
  rfl

theorem wave_sub (ξ η x : ZMod p) : wave (ξ-η) x = wave ξ x * star (wave η x) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

theorem wave_scale (ξ a x : ZMod p) : wave ξ (a*x) = wave (a*ξ) x := by
  unfold wave
  rw [mul_comm a x,mul_assoc]

theorem wave_diag (ξ x : ZMod p) : wave ξ x * star (wave ξ x) = 1 := by
  rw [← wave_sub,sub_self,wave_zero]

theorem wave_mean (ξ : ZMod p) : (𝔼 x, wave ξ x) = if ξ = 0 then 1 else 0 := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  unfold wave
  rw [FreeNumerator.char_orthogonal]
  split <;> simp [hp]

theorem orth (ξ η : ZMod p) :
    (𝔼 x, wave ξ x * star (wave η x)) = if ξ = η then 1 else 0 := by
  simp_rw [← wave_sub,wave_mean,sub_eq_zero]

theorem orth_sum (x y : ZMod p) :
    ∑ ξ, star (wave ξ x)*wave ξ y = if y = x then (p:ℂ) else 0 := by
  have he (ξ : ZMod p) : star (wave ξ x)*wave ξ y = ZMod.stdAddChar (ξ*(y-x)) := by
    rw [wave_comm ξ x,wave_comm ξ y,mul_comm,← wave_sub]
    rfl
  simp_rw [he,FreeNumerator.char_orthogonal,sub_eq_zero]

theorem inversion (V : ZMod p → ℂ) (x : ZMod p) :
    ∑ ξ, ft V ξ * wave ξ x = V x := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [ft,expect_mul,mul_assoc,← expect_sum_comm,← mul_sum,orth_sum]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp [hp]

theorem ft_shift (V : ZMod p → ℂ) (ξ h : ZMod p) :
    ft (fun x => V (x+h)) ξ = ft V ξ * wave ξ h := by
  rw [ft,ft,expect_mul]
  refine Fintype.expect_equiv (Equiv.addRight h) _ _ ?_
  intro x
  rw [Equiv.coe_addRight,wave_shift,star_mul,mul_comm (star (wave ξ h))]
  have he : star (wave ξ h)*wave ξ h = 1 := (mul_comm ..).trans (wave_diag ..)
  rw [mul_assoc,mul_assoc,he,mul_one]

theorem pairing (V W : ZMod p → ℂ) :
    (𝔼 x, V x*star (W x)) = ∑ ξ, ft V ξ * star (ft W ξ) := by
  conv_lhs => arg 2;ext x;rw [← inversion W x]
  simp only [star_sum,star_mul,mul_sum,expect_sum_comm,ft]
  exact sum_congr rfl fun ξ _ => by rw [expect_mul];exact expect_congr rfl fun _ _ => by ring

theorem parseval (V : ZMod p → ℂ) : (∑ ξ, ‖ft V ξ‖^2) = 𝔼 x, ‖V x‖^2 := by
  simp_rw [Plane.re_square]
  rw [← expect_re,pairing,Complex.re_sum]

theorem mass {V : ZMod p → ℂ} (hv : UnitBound V) : (∑ ξ, ‖ft V ξ‖^2) ≤ 1 := by
  rw [parseval]
  exact (expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hv x)).trans_eq
    (Fintype.expect_const _)

theorem ft_unit {V : ZMod p → ℂ} (hv : UnitBound V) : UnitBound (ft V) := by
  intro ξ
  refine mean_unit fun x => ?_
  rw [norm_mul,norm_star,wave_norm,mul_one]
  exact hv x

theorem ft_sum {ι : Type*} (s : Finset ι) (V : ι → ZMod p → ℂ) (ξ : ZMod p) :
    ft (fun x => ∑ i ∈ s, V i x) ξ = ∑ i ∈ s, ft (V i) ξ := by
  simp only [ft,sum_mul,expect_sum_comm]

theorem ft_mul (u : ℂ) (V : ZMod p → ℂ) (ξ : ZMod p) :
    ft (fun x => u * V x) ξ = u * ft V ξ := by
  simp only [ft,mul_assoc,mul_expect]

theorem ft_wave (ξ η : ZMod p) : ft (wave ξ) η = if ξ = η then 1 else 0 := orth ξ η

theorem ft_modulate (V : ZMod p → ℂ) (ξ a : ZMod p) :
    ft (fun x => V x*wave a x) ξ = ft V (ξ-a) := by
  simp only [ft,wave_sub,star_mul,star_star,mul_assoc]

theorem ft_product (V W : ZMod p → ℂ) (ξ : ZMod p) :
    ft (fun x => V x*star (W x)) ξ =
      ∑ y, ft V y * star (ft W (y-ξ)) := by
  have he := pairing V (fun x => W x * wave ξ x)
  simp_rw [ft_modulate] at he
  rw [← he,ft]
  refine expect_congr rfl fun x _ => ?_
  rw [star_mul]
  ring

theorem ft_horizontal (V : ZMod p → ℂ) (ξ h : ZMod p) :
    ft (deltaPlus V h) ξ = ∑ y, (ft V y * star (ft V (y-ξ))) * wave y h := by
  unfold deltaPlus
  rw [ft_product (fun x => V (x+h))]
  exact sum_congr rfl fun y _ => by rw [ft_shift];ring

end Spectrum

end
end
end Complements
