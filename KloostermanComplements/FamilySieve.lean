module

public import KloostermanComplements.MellinSlot
public import PrimeVariance.HybridGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous large sieve for the disjoint pool of primitive characters -/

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

abbrev Levels (R : ℕ) := ↥(Icc 1 R)

def level (d : Levels R) := d.val

instance level_ne (d : Levels R) : NeZero (level d) :=
  ⟨Nat.ne_of_gt (mem_Icc.mp d.property).1⟩

theorem level_injective : Function.Injective (level (R := R)) :=
  fun _ _ he => Subtype.ext he

theorem pool_sum_values (R : ℕ) (H : (ℕ → ℂ) → ℝ) :
    ∑ f ∈ pool R, H f.value =
      ∑ u : Characters (level (R := R)), H (values level u) := by
  rw [sum_pool,Fintype.sum_sigma,← sum_coe_sort (Icc 1 R)
    (fun d => ∑ f ∈ group d, H f.value)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_group (mem_Icc.mp d.property).1]
  rfl

theorem pool_local (hr : 0 < R) : LocalSieve (pool R) Frequency.value ((R:ℝ)^2) := by
  have hR : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hb (d : Levels R) : (level d:ℝ) ≤ 2*R := by
    have hu : (level d:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp d.property).2
    linarith
  have h := local_fixed level level_injective hR hb 1 univ
  rw [show (fun i : Levels R => level i * 1) = level from funext fun _ => Nat.mul_one _] at h
  simp only [Nat.cast_one,mul_one] at h
  refine ⟨one_le_pow₀ hR,?_,?_⟩
  · intro f i j
    simp only [Frequency.value,Nat.cast_mul,map_mul]
  intro s N q hn hs a
  rw [pool_sum_values R (fun y => ‖∑ j ∈ s, a j * y j‖^2)]
  exact h.bound hn hs a

def Block (I : Finset ℕ) (L : ℝ) : Prop :=
  ∀ i ∈ I, L < i ∧ (i:ℝ) ≤ 2*L

theorem Block.grid (hi : Block I L) (hl : 0 < L) (hr : 0 < R) (hj : 0 < J) :
    SieveBound (heights J ×ˢ pool R) I (film Frequency.value)
      (hybridConstant*(J*(R:ℝ)^2+2*L)) := by
  have h : Within I (2*L) := by
    intro i hi'
    obtain ⟨ha,hb⟩ := hi i hi'
    exact ⟨by exact_mod_cast hl.trans ha,hb⟩
  apply (pool_local hr).hybrid (x := log L) hj (by positivity) h
  intro i hi'
  obtain ⟨ha,hb⟩ := hi i hi'
  have hu := Real.log_le_log (hl.trans ha) hb
  rw [Real.log_mul (by norm_num) hl.ne'] at hu
  unfold PrimeVariance.Height.point
  constructor
  · linarith [Real.log_le_log hl ha.le]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end Model

end
end
end Complements
