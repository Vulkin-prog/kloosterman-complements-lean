module

public import KloostermanComplements.MinorControl
public import PrimeVariance.Schwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poisson normalization of the linearized logarithmic kernel -/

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
open PrimeVariance.Smooth

structure WindowTest (w₀ : 𝓢(ℝ, ℂ)) : Prop where
  center : w₀ 0 = 1
  support : ∀ t, w₀ t ≠ 0 → |t| ≤ 1

theorem WindowTest.kernel (hw : WindowTest w₀) (ht : 0 < T) (u : ℝ) :
    arch T w₀ u = (T:ℂ) * 𝓕 w₀ (-T*u) := by
  have he := fourier_dilate w₀ (inv_pos.mpr ht) (-u)
  rw [inv_inv,div_inv_eq_mul,show -u*T = -T*u by ring] at he
  rw [arch,← he,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [dilate_apply,div_eq_inv_mul,smul_eq_mul,mul_comm (w₀ _),additive]
    push_cast
    congr 2
    ring
  intro t h
  by_cases hn : w₀ (t/T) = 0
  · rw [hn,zero_mul]
  have hs := hw.support _ hn
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul] at hs
  exact (h (abs_le.mp hs)).elim

def flatSample (g₀ : 𝓢(ℝ, ℂ)) (T y : ℝ) (h : ℤ) :=
  ((T/y:ℝ):ℂ) * g₀ (T*h/y)

theorem flat_sum (g₀ : 𝓢(ℝ, ℂ)) (ht : 0 < T) (hy : 0 < y) :
    Summable (flatSample g₀ T y) := by
  have h := (summable_scaled g₀ (show y/T ≠ 0 by positivity)).mul_left ((T/y:ℝ):ℂ)
  exact h.congr fun i => by
    change _ * g₀ (i/(y/T)) = _
    rw [flatSample,show (i:ℝ)/(y/T) = T*i/y by field_simp]

theorem WindowTest.normalize (hw : WindowTest w₀) (ht : 0 < T) (hy : T < y) :
    ∑' h : ℤ, flatSample (𝓕 w₀) T y h = 1 := by
  have hy' := ht.trans hy
  have hp := poisson w₀ (div_pos hy' ht) 0
  rw [tsum_eq_single 0] at hp
  · rw [Int.cast_zero,add_zero,mul_zero,hw.center] at hp
    refine Eq.trans (tsum_congr fun j => ?_) hp.symm
    rw [flatSample,inv_div,mul_zero,PrimeVariance.phase_zero,mul_one,
      show (j:ℝ)/(y/T) = T*j/y by field_simp]
  intro j hj
  rw [zero_add]
  by_contra hn
  have h := hw.support _ hn
  have hj' : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| from abs_pos.mpr hj)
  rw [abs_mul,abs_of_pos (div_pos hy' ht)] at h
  exact (one_lt_div ht |>.mpr hy).not_ge
    ((le_mul_of_one_le_right (div_pos hy' ht).le hj').trans h)

end FourierModel

end
end
end Complements
