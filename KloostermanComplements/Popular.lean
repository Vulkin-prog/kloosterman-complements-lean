module

public import KloostermanComplements.BalancedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large degrees and the elementary geometry of a dyadic interval -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {ι : Type*} {M D V : ℝ} {a b : ℤ}

theorem dyad_bound (hm : 1 ≤ M) : ((dyad M).card:ℝ) ≤ 2*M := by
  have hp : (0:ℝ) ≤ M := by linarith
  have hl := Int.floor_nonneg.mpr hp
  have hu := Int.floor_mono (by linarith : M ≤ 2*M)
  rw [dyad,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  exact (sub_le_self _ (by exact_mod_cast hl : (0:ℝ) ≤ ⌊M⌋)).trans (Int.floor_le _)

theorem dyad_abs (hm : 1 ≤ M) (ha : a ∈ dyad M) : |(a:ℝ)| ≤ 2*M := by
  obtain ⟨hl,hu⟩ := mem_dyad.mp ha
  rwa [abs_of_pos (by linarith : 0 < (a:ℝ))]

theorem dyad_gap (ha : a ∈ dyad M) (hb : b ∈ dyad M) : |(a:ℝ)-b| ≤ M := by
  obtain ⟨al,au⟩ := mem_dyad.mp ha
  obtain ⟨bl,bu⟩ := mem_dyad.mp hb
  rw [abs_le]
  constructor <;> linarith

theorem dyad_sub (ha : a ∈ dyad M) (hb : b ∈ dyad M) : a-b ∈ Plane.axis M :=
  Plane.mem_axis.mpr (by rw [Int.cast_sub];exact dyad_gap ha hb)

def popular (s : Finset ι) (f : ι → ℝ) (T : ℝ) := s.filter fun i => T ≤ f i

theorem popular_bound {s : Finset ι} {f : ι → ℝ} {T A B : ℝ} (ht : 0 ≤ T) (_hb : 0 < B)
    (hu : (s.card:ℝ) ≤ A) (hf : ∀ i ∈ s, f i ≤ B) :
    (∑ i ∈ s, f i) ≤ A*T + ((popular s f T).card:ℝ)*B := by
  rw [← sum_filter_add_sum_filter_not s (fun i => T ≤ f i) f,add_comm]
  apply add_le_add
  · have hh := sum_le_card_nsmul (s.filter fun i => ¬ T ≤ f i) f T
      (fun _ hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
    rw [nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hu) ht)
  · simpa only [popular,nsmul_eq_mul] using
      sum_le_card_nsmul (popular s f T) f B (fun i hi => hf i (mem_filter.mp hi).1)

theorem popular_lower {s : Finset ι} {f : ι → ℝ} {T A B L : ℝ} (ht : 0 ≤ T) (hb : 0 < B)
    (hu : (s.card:ℝ) ≤ A) (hf : ∀ i ∈ s, f i ≤ B)
    (h : A*T + L*B ≤ ∑ i ∈ s, f i) :
    L ≤ ((popular s f T).card:ℝ) := by
  exact le_of_mul_le_mul_right (le_of_add_le_add_left (h.trans (popular_bound ht hb hu hf))) hb

end Rows

end
end
end Complements
