module

public import KloostermanComplements.IntervalCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Room and rounding at the model parameters -/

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

theorem scale_height (hx : 1 ≤ X) :
    (index X:ℝ)^2 ≤ Model.height X ∧ Model.height X ^ 2 * (index X:ℝ)^5 ≤ X := by
  have hp := zero_lt_one.trans_le hx
  have he := (scale_index hx).2.1
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hp.le,Model.height]
    norm_num
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) he 5)
    (sq_nonneg _)).trans ?_
  unfold Model.height
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/300:ℝ)*↑(2:ℕ)+
    1/600*↑(5:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)

theorem scale_radius (hx : 4 ≤ X) : (index X:ℝ)/X ≤ arcRadius (index X) := by
  have hx' : 1 ≤ X := by linarith
  have hp := zero_lt_one.trans_le hx'
  obtain ⟨hl,hu⟩ := scale_height hx'
  have hr := (scale_index hx').1
  have he : 4*(index X:ℝ)^3 ≤ X := by
    obtain hr'|hr' := (show index X = 1 ∨ 2 ≤ index X by omega)
    · simpa only [hr',Nat.cast_one,one_pow,mul_one] using hx
    refine le_trans ?_ hu
    have hr'' : 2 ≤ (index X:ℝ) := by exact_mod_cast hr'
    have h₀ : 4 ≤ Model.height X := by nlinarith
    have h : 4 ≤ Model.height X^2 := by nlinarith
    exact mul_le_mul h (pow_le_pow_right₀ (by linarith : 1 ≤ (index X:ℝ))
      (by decide : 3 ≤ 5)) (by positivity) (sq_nonneg _)
  rw [arcRadius,div_le_div_iff₀ hp (by positivity)]
  nlinarith

theorem standard_parameters (hx : 4 ≤ X) (hc : Cutoff Ψ B)
    (hΨ : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1) (hg : Decay g₀ C) :
    Parameters X (Model.height X) B C g₀ Ψ := by
  have h : 1 < X := by linarith
  exact ⟨hx,Real.one_le_rpow h.le (by norm_num),
    (Real.rpow_lt_rpow_of_exponent_lt h (by norm_num : (1/300:ℝ) < 1)).trans_eq
      (Real.rpow_one _),hc,hΨ,hg⟩

omit [NeZero p] in
theorem scale_data (hx : 1 ≤ X) (hp : 4000*X ≤ p) (huv : U*V = X)
    (hu : X^(1/5:ℝ) ≤ U) (hv : X^(1/5:ℝ) ≤ V)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) (hb : ∀ i ∈ dyad V, ‖b i‖ ≤ X^(θ/8)) :
    Data p (index X) X U V (X^(θ/8)) a b := by
  have he := (scale_index hx).2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/600:ℝ) ≤ 1/5))
  exact ⟨(scale_index hx).1,huv,he.trans hu,he.trans hv,hp,by positivity,ha,hb⟩

theorem scale_root (hx : 1 ≤ X) :
    X/√(index X:ℝ) ≤ 2*X^(1-(1/600:ℝ)/2) := by
  have hp := zero_lt_one.trans_le hx
  have hr := (scale_index hx).1
  have hr' : 1 ≤ (index X:ℝ) := by exact_mod_cast hr
  have ht := Nat.lt_floor_add_one (X^(1/600:ℝ))
  have he : X^((1/600:ℝ)/2) ≤ 2*√(index X:ℝ) := by
    rw [show (1/600:ℝ)/2 = (1/600:ℝ)*(1/2) by ring,Real.rpow_mul hp.le,
      ← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    change X^(1/600:ℝ) < (index X:ℝ)+1 at ht
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  rw [Real.rpow_sub hp,Real.rpow_one,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith

omit [NeZero p] in
theorem prime_room (hx : 20 ≤ X) (hp : (p:ℝ) ≤ 8000*X) : (p:ℝ) ≤ X^4 := by
  have he : 8000 ≤ X^3 := by
    exact (by norm_num : (8000:ℝ) = 20^3).trans_le (pow_le_pow_left₀ (by norm_num) hx 3)
  exact hp.trans ((mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ X)).trans_eq (by ring))

end FourierModel

end
end
end Complements
