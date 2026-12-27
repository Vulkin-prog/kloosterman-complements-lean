module

public import KloostermanComplements.SubsampleIdentity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit uniform estimates for the three errors of a high atom -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

structure Budget (p R : ℕ) (A K Q T : ℝ) : Prop where
  range : 1 ≤ R
  scale : 1 ≤ A
  jump : 0 ≤ K
  param : 1 ≤ T
  size : 8*R ≤ p
  room : 2*(R:ℝ)^2*T^2 ≤ p
  step : 8*(R:ℝ)*T*A^3 < (p:ℝ)
  norm : 1 ≤ Q
  start : A ≤ Q
  weight : K ≤ Q
  logs : 1 + log p ≤ Q
  divisors : ∀ i ∈ Icc 1 p, ((Nat.divisors i).card:ℝ) ≤ Q

theorem root_compare (hz : 1 ≤ Z) : √Z ≤ Z := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith,by nlinarith⟩

theorem high_error (hQ : 1 ≤ Q) (hk : K ≤ Q) (ha : 1 ≤ A)
    (hA : A ≤ Q) (hz : 1 ≤ Z) (hZ : Z ≤ T) (ht : |t| ≤ T) (hb : B ≤ Q)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : v*T^2 ≤ u) (hl : 1+log u ≤ Q) :
    B/√Z + loss K Z u + 8*v*((K+7* |t| *A)/u) ≤
      (3*Q*Z^(-(1/16):ℝ))^8 := by
  have hp := zero_lt_one.trans_le hz
  have hq := zero_lt_one.trans_le hQ
  have ht' := hp.trans_le hZ
  have hu' := zero_lt_one.trans_le hu
  have hv' := zero_lt_one.trans_le hv
  have hr := Real.sqrt_pos.mpr hp
  have hr' := (root_compare hz).trans hZ
  have hs : √Z ≤ u := by
    refine hr'.trans (le_trans ?_ hw)
    exact le_trans (by nlinarith : T ≤ T^2) (le_mul_of_one_le_left (by positivity) hv)
  have he : 2/u ≤ 2/√Z := div_le_div_of_nonneg_left (by norm_num) hr hs
  have hf : 16*(9+4*K)*(1+log u)^2/|Z| ≤ 208*Q^3/√Z := by
    rw [abs_of_pos hp]
    have hn : 0 ≤ 1 + log u := by linarith [Real.log_nonneg hu]
    refine div_le_div₀ (by positivity) ?_ hr (root_compare hz)
    calc
      _ ≤ 16*(13*Q)*Q^2 := by gcongr;linarith
      _ = _ := by ring
  have hg : K + 7* |t| *A ≤ 8*T*Q := by
    have := le_mul_of_one_le_left hq.le (hz.trans hZ)
    calc
      _ ≤ K + 7*T*Q := by gcongr
      _ ≤ _ := by linarith
  have hi : 8*v*((K+7* |t| *A)/u) ≤ 64*Q/√Z := by
    rw [← mul_div_assoc,div_le_div_iff₀ hu' hr]
    calc
      _ ≤ 8*v*(8*T*Q)*T := by gcongr
      _ = 64*Q*(v*T^2) := by ring
      _ ≤ _ := by gcongr
  rw [loss]
  refine (add_le_add (add_le_add (div_le_div_of_nonneg_right hb hr.le)
    (add_le_add he hf)) hi).trans ?_
  rw [← add_div,← add_div,← add_div]
  have hi' : Q+(2+208*Q^3)+64*Q ≤ (3*Q)^8 := by
    have hs₁ := pow_le_pow_right₀ hQ (by decide : 1 ≤ (8:ℕ))
    have hs₃ := pow_le_pow_right₀ hQ (by decide : 3 ≤ (8:ℕ))
    linarith [one_le_pow₀ hQ (n := 8)]
  refine (div_le_div_of_nonneg_right hi' hr.le).trans_eq ?_
  rw [mul_pow (3*Q),← Real.rpow_mul_natCast hp.le,
    show (-(1/16):ℝ)*↑(8:ℕ) = -(1/2) by norm_num,
    Real.rpow_neg hp.le,Real.sqrt_eq_rpow,div_eq_mul_inv]

end Mellin

end
end
end Complements
