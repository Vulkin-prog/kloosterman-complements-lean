module

public import KloostermanComplements.GridIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous hybrid second moment by averaging translations of the logarithmic grid -/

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

def transform (I : Finset ℕ) (c : ℕ → ℂ) (f : Frequency) (t : ℝ) :=
  ∑ i ∈ I, c i * f.value i * additive (-(t * log i))

theorem transform_continuous (I : Finset ℕ) (c : ℕ → ℂ) (f : Frequency) :
    Continuous (transform I c f) := by
  unfold transform additive
  fun_prop

theorem transform_grid (hi : Block I L) (hl : 0 < L)
    (c : ℕ → ℂ) (f : Frequency) (t : ℝ) (j : ℤ) :
    transform I c f (-(t+j/128)) =
      ∑ i ∈ I, c i * additive (t*log i) * film Frequency.value (j,f) i := by
  refine sum_congr rfl fun i h => ?_
  have hp : 0 < i := by exact_mod_cast hl.trans (hi i h).1
  simp only [film,modulation,ite_eq_right hp.ne']
  have he : -(-(t+j/128)*log i) = t*log i + j*(log i/128) := by ring
  rw [he,additive_add]
  change _ = _ * (f.value i * additive _)
  ring

theorem grid_energy (hi : Block I L) (hl : 0 < L) (hr : 0 < R) (hj : 0 < J)
    (c : ℕ → ℂ) (t : ℝ) :
    (∑ j ∈ heights J, ∑ f ∈ pool R, ‖transform I c f (-(t+j/128))‖^2) ≤
      hybridConstant * (J*(R:ℝ)^2+2*L) * ∑ i ∈ I, ‖c i‖^2 := by
  have h := hi.grid hl hr hj (fun i => c i * additive (t*log i))
  rw [sum_product] at h
  simp only [norm_mul,additive_norm,mul_one] at h
  simpa only [transform_grid hi hl] using h

def energy (I : Finset ℕ) (c : ℕ → ℂ) (f : Frequency) (T : ℝ) :=
  ∫ t in Mellin.window T, ‖transform I c f t‖^2

theorem energy_nonneg (I : Finset ℕ) (c : ℕ → ℂ) (f : Frequency) (T : ℝ) :
    0 ≤ energy I c f T := integral_nonneg fun _ => sq_nonneg _

theorem hybrid_exact (hi : Block I L) (hl : 0 < L) (hr : 0 < R)
    (ht : 0 ≤ T) (hj : 0 < J) (hw : 128*T ≤ J) (c : ℕ → ℂ) :
    (∑ f ∈ pool R, energy I c f T) ≤
      (hybridConstant * (J*(R:ℝ)^2+2*L) * ∑ i ∈ I, ‖c i‖^2)/128 := by
  have hc (f : Frequency) := (transform_continuous I c f).norm.pow 2
  have hg : Continuous (fun t => ∑ f ∈ pool R, ‖transform I c f t‖^2) :=
    continuous_finsetSum _ (fun f _ => hc f)
  have he := negative_grid hg (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    ht hw (grid_energy hi hl hr hj c)
  rw [integral_finsetSum] at he
  · exact he
  exact fun f _ => (hc f).integrableOn_Icc

theorem hybrid (hi : Block I L) (hl : 0 < L) (hr : 0 < R)
    (ht : 1 ≤ T) (hL : (R:ℝ)^2*T ≤ L) (c : ℕ → ℂ) :
    (∑ f ∈ pool R, energy I c f T) ≤
      2 * hybridConstant * L * ∑ i ∈ I, ‖c i‖^2 := by
  have ht' := zero_lt_one.trans_le ht
  let J := ⌈128*T⌉₊
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hb : (J:ℝ) ≤ 129*T := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 128*T by positivity)
    dsimp [J]
    linarith
  refine (hybrid_exact hi hl hr ht'.le hj (Nat.le_ceil _) c).trans ?_
  have h : (J:ℝ)*R^2+2*L ≤ 256*L := by
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (R:ℝ))]
  rw [div_le_iff₀ (by norm_num)]
  calc
    _ ≤ hybridConstant * (256*L) * ∑ i ∈ I, ‖c i‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hybridConstant_pos.le)
        (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

end Model

end
end
end Complements
