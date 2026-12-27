module

public import KloostermanComplements.ProductCorrelation
public import KloostermanComplements.ProgressionMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Opening the two long variables at their integer difference -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {M N S C : ℝ} {a d ℓ β ξ : ZMod p}
  {m n h : ℤ} {F G H : ZMod p → ℂ} {A B : ℤ → ℂ}

def joint (N : ℝ) (h : ℤ) := (dyad N).filter fun n => n+h ∈ dyad N

theorem mem_joint : n ∈ joint N h ↔ n ∈ dyad N ∧ n+h ∈ dyad N := mem_filter

theorem joint_interval (N : ℝ) (h : ℤ) :
    joint N h = Icc (max (⌊N⌋+1) (⌊N⌋+1-h)) (min ⌊2*N⌋ (⌊2*N⌋-h)) := by
  ext i
  simp only [mem_joint,dyad,mem_Ioc,mem_Icc,le_min_iff,max_le_iff]
  omega

theorem paired_sum (hn : 1 ≤ N) (F : ℤ → ℤ → ℝ) :
    (∑ z ∈ dyad N ×ˢ dyad N, F z.1 z.2) =
      ∑ h ∈ Plane.axis (2*N), ∑ n ∈ joint N h, F (n+h) n := by
  rw [sum_product,sum_comm]
  unfold joint
  simp_rw [sum_filter]
  rw [sum_comm (s := Plane.axis (2*N))]
  refine sum_congr rfl fun n hn' => ?_
  rw [← sum_filter]
  refine Eq.symm (sum_bij' (fun h _ => n+h) (fun k _ => k-n)
    (fun h hh => (mem_filter.mp hh).2) ?_ (fun _ _ => by ring)
    (fun _ _ => by ring) (fun _ _ => rfl))
  intro k hk
  obtain ⟨hl,hu⟩ := mem_dyad.mp hk
  obtain ⟨hl',hu'⟩ := mem_dyad.mp hn'
  refine mem_filter.mpr ⟨Plane.mem_axis.mpr ?_,by simpa only [add_sub_cancel] using hk⟩
  rw [Int.cast_sub,abs_le];constructor <;> linarith

theorem joint_small (hn : 1 ≤ N) (h : ℤ) (ξ : ZMod p) :
    ‖∑ n ∈ joint N h, wave ξ (n:ZMod p)‖ ≤ 2*N := by
  refine (norm_sum_le _ _).trans ?_
  simp only [wave_norm,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (dyad_bound hn)

theorem joint_off (hn : 1 ≤ N) (hs : 0 < S) (h : ℤ) (hx : ¬ Near (frac ξ) (S/N)) :
    ‖∑ n ∈ joint N h, wave ξ (n:ZMod p)‖ ≤ N/(2*S) := by
  have hp := zero_lt_one.trans_le hn
  rw [joint_interval]
  simp_rw [wave_frac]
  have hl := ladder_bound (max (⌊N⌋+1) (⌊N⌋+1-h)) (min ⌊2*N⌋ (⌊2*N⌋-h)) (frac ξ)
  have he := (lt_of_not_ge (mt near_iff.mpr hx)).le
  have hi := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _)).trans hl
  rw [le_div_iff₀ (by positivity)]
  have he' : ∀ a : ℝ, a * (2*(S/N)) ≤ 1 → a*(2*S) ≤ N := by
    intro a ha
    field_simp at ha
    linarith
  exact he' _ hi

end Products

end
end
end Complements
