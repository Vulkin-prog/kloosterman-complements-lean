module

public import KloostermanComplements.Popular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing many differences and a common auxiliary integer -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ} {G M D T : ℝ}

theorem some_average {f : ι → ℝ} (ht : 0 ≤ T) (hu : (s.card:ℝ) ≤ G)
    (hs : s.Nonempty) (hf : G*T ≤ ∑ i ∈ s, f i) : ∃ i ∈ s, T ≤ f i :=
  exists_le_of_sum_le (f := fun _ => T) hs (by
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu ht).trans hf)

theorem one_value {P : ι → κ → Prop} [Nonempty κ] (ht : 0 ≤ T)
    (hu : (t.card:ℝ) ≤ G) (hl : G*T ≤ s.card) (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∃ j ∈ t, P i j) :
    ∃ j ∈ t, ∃ r : Finset ι, T ≤ r.card ∧ ∀ i ∈ r, i ∈ s ∧ P i j := by
  choose! f hf hp using h
  obtain ⟨i,hi⟩ := hs
  have he := card_eq_sum_card_fiberwise (s := s) (t := t) (f := f) fun i hi => hf i hi
  have hh : G*T ≤ ∑ j ∈ t, ((s.filter fun i => f i = j).card:ℝ) := by
    rw [← Nat.cast_sum,← he]
    exact hl
  obtain ⟨j,hj,hc⟩ := some_average ht hu ⟨_,hf i hi⟩ hh
  refine ⟨j,hj,_,hc,?_⟩
  intro k hk
  obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
  exact ⟨hk1,hk2 ▸ hp k hk1⟩

def repeated (s : Finset ℤ) (h : ℤ) := s.filter fun i => i+h ∈ s

theorem differences_mass {s : Finset ℤ} (h : s ⊆ dyad M) :
    (s.card:ℝ)^2 ≤ ∑ j ∈ Plane.axis M, ((repeated s j).card:ℝ) := by
  let f (z : ℤ × ℤ) := z.1-z.2
  have he := card_eq_sum_card_fiberwise (s := s ×ˢ s) (t := Plane.axis M) (f := f)
    fun _ hi => dyad_sub (h (mem_product.mp hi).1) (h (mem_product.mp hi).2)
  rw [card_product] at he
  rw [sq,← Nat.cast_mul,he,Nat.cast_sum]
  refine sum_le_sum ?_
  intro j hj
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    change x-y = j at he
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨hy,by rw [← he];simpa using hx⟩
  · rintro ⟨x,y⟩ h1 ⟨a,b⟩ h2 he
    have hh : x-y = j := (mem_filter.mp h1).2
    have hg : a-b = j := (mem_filter.mp h2).2
    change y = b at he
    exact Prod.ext (by dsimp;omega) he

theorem many_shifts {s : Finset ℤ} (hm : 1 ≤ M) (hd : 0 < D)
    (h : s ⊆ dyad M) (hs : M/D ≤ s.card) :
    ∃ r : Finset ℤ, M/(4*D^2) ≤ r.card ∧
      ∀ j ∈ r, |(j:ℝ)| ≤ M ∧ M/(6*D^2) ≤ (repeated s j).card := by
  have hp := zero_lt_one.trans_le hm
  let f (j : ℤ) := ((repeated s j).card:ℝ)
  have he (j : ℤ) (_ : j ∈ Plane.axis M) : f j ≤ 2*M :=
    (Nat.cast_le.mpr (card_le_card (Subset.trans (filter_subset _ _) h))).trans (dyad_bound hm)
  refine ⟨popular (Plane.axis M) f (M/(6*D^2)),popular_lower (by positivity)
    (by positivity) (Plane.axis_size hm) he ?_,fun j hj => ⟨Plane.mem_axis.mp
      (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩⟩
  refine le_trans (le_of_eq ?_ : _ ≤ (M/D)^2)
    ((pow_le_pow_left₀ (by positivity) hs 2).trans (differences_mass h))
  field_simp
  ring

end Rows

end
end
end Complements
