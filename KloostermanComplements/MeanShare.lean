module

public import KloostermanComplements.MeanIndependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The last two square roots in the moving-window estimate -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p] [NeZero T] [NeZero R]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {U : ℝ} {ℓ : ZMod p}

def spreadCost (C : ℝ) := 264*(1+216*√(energyCost C))

theorem spreadCost_positive (C : ℝ) : 0 < spreadCost C := by unfold spreadCost;positivity

omit [NeZero R] in
theorem share_arithmetic {A : ℝ} (hc₁ : 1 ≤ C) (hs : 0 < S)
    (hd : S^512 ≤ D) (hr : S^128 ≤ R)
    (he : (A/264)^256 ≤ 1/(R:ℝ)^2+216*√(energyCost C/D)) :
    A ≤ spreadCost C/S := by
  have hc := (energyCost_positive hc₁).le
  have hi : √(energyCost C/D) ≤ √(energyCost C)/S^256 := by
    have hh := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hc (by positivity) hd)
    rwa [Real.sqrt_div hc (S^512),show S^512 = (S^256)^2 by rw [← pow_mul],
      Real.sqrt_sq (by positivity)] at hh
  have hh : 1/(R:ℝ)^2 ≤ 1/S^256 := by
    rw [show S^256 = (S^128)^2 by rw [← pow_mul]]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hr 2)
  have hu : (A/264*S)^256 ≤ 1+216*√(energyCost C) := by
    rw [mul_pow,← le_div_iff₀ (by positivity)]
    exact he.trans ((add_le_add hh (mul_le_mul_of_nonneg_left hi (by norm_num))).trans_eq
      (by ring))
  have hm : 1 ≤ 1+216*√(energyCost C) := le_add_of_nonneg_right (by positivity)
  have hn := le_of_pow_le_pow_left₀ (by decide : (256:ℕ) ≠ 0) (zero_le_one.trans hm)
    (hu.trans (le_self_pow₀ hm (by decide)))
  rw [le_div_iff₀ hs,spreadCost]
  linarith

def moving (M N S : ℝ) (g : ZMod p → ℂ) (ℓ : ZMod p) (b : ℤ → ℝ) :=
  𝔼 i ∈ Plane.axis (2*N), rowShare M N S (b i) g (ℓ*i)

theorem final_window (hh : Strip h T M) (hm : 2 ≤ M) (hn : M ≤ N)
    (hc : 1 ≤ C) (hs : 0 < S) (hw : Width p (S/N)) (hR : R*(2*(S/N)) ≤ 1/16)
    (hr : S^128 ≤ R) (hrt : R ≤ T) (hd : S^512 ≤ D)
    (hg : UnitBound g) (b : ℤ → ℝ)
    (he : (𝔼 i ∈ Plane.axis (2*N), hMean T R 0 (screen h M N S (b i) g (ℓ*i)) (2*R*T)) ≤
      energyCost C/D) :
    moving M N S g ℓ b ≤ spreadCost C/S := by
  have hnp : 0 < N := by linarith
  have hi := axis_live (show 1 ≤ 2*N by linarith)
  let A (i : ℤ) := rowShare M N S (b i) g (ℓ*i)/264
  let V (i : ℤ) := screen h M N S (b i) g (ℓ*i)
  let G (i : ℤ) := hMean T R 0 (V i) (2*R*T)
  have hg' (i : ℤ) : 0 ≤ G i := hMean_nn ..
  have hu (i : ℤ) : A i ^ 256 ≤ 1/(R:ℝ)^2 + 216*√(G i) := by
    rw [show (256:ℕ) = 4*64 by decide,pow_mul]
    have h₁ := shared_gain hh hm hw hR (by positivity) (b i) hg (ℓ*i)
    have h₂ := short_window (ℓ*(i:ZMod p)) 0 (screen_unit hw hg h M (b i) (ℓ*i)) hrt
    exact (pow_le_pow_left₀ (pow_nonneg (div_nonneg share_nn (by norm_num)) 4) h₁ 64).trans h₂
  have ht := power_mean hi A (fun _ => div_nonneg share_nn (by norm_num)) 8
  rw [show (2^8:ℕ) = 256 by decide] at ht
  have hx := ht.trans (expect_le_expect fun i _ => hu i)
  rw [expect_add_distrib,expect_const hi,← mul_expect] at hx
  have hy := (root_mean hi G hg').trans (Real.sqrt_le_sqrt he)
  apply share_arithmetic hc hs hd hr
  rw [moving,expect_div]
  exact hx.trans (add_le_add_right (mul_le_mul_of_nonneg_left hy (by norm_num)) _)

end Products

end
end
end Complements
