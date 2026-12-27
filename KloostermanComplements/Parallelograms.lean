module

public import KloostermanComplements.WeightedTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row parallelograms with one exceptional vertex -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

abbrev Trip := ℤ × ℤ × ℤ

def Para (s : Finset ℤ) (f : ℤ → ℝ) (w : ℝ) (a x y : ℤ) :=
  a ∈ s ∧ x ∈ s ∧ y ∈ s ∧ x+y-a ∈ s ∧ Near (f a + f (x+y-a) - f x - f y) w

def triples (s : Finset ℤ) (f : ℤ → ℝ) (w : ℝ) :=
  (s ×ˢ s ×ˢ s).filter fun t : Trip => Para s f w t.1 t.2.1 t.2.2

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}
variable {w : ℝ}

@[simp] theorem mem_triples : (a,x,y) ∈ triples s f w ↔ Para s f w a x y := by
  simp only [triples,mem_filter,mem_product]
  exact ⟨fun h => h.2,fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h⟩⟩

theorem Para.switch (h : Para s f w a x y) : Para s f w a y x := by
  unfold Para at *
  rw [add_comm y x]
  exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.change (by ring) le_rfl⟩

theorem Para.flip (h : Para s f w a x y) : Para s f w x a (x+y-a) := by
  unfold Para at *
  rw [show a+(x+y-a)-x = y by ring]
  exact ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.neg.change (by ring) le_rfl⟩

theorem Para.gate (h : Para s f (Z/(M*N)) a x y) (hm : 1 ≤ M)
    (hs : s ⊆ dyad M) (hw : ∀ i ∈ s, Near (i*f i-b) (Z/N)) :
    Near (cross a (f a) x y (f y) (f x)) (6*Z/N) := by
  have hp := zero_lt_one.trans_le hm
  have hd := h.2.2.2.1
  have he := h.2.2.2.2.mul_le _ (dyad_abs hm (hs hd))
  have ht : Near (fourth b a x y (f a) (f x) (f y)) (3*Z/N) :=
    ((hw _ hd).sub he).change (by unfold fourth; ring) (le_of_eq (by field_simp; ring))
  exact (cross_gate (hw _ h.1) (hw _ h.2.1) (hw _ h.2.2.1) ht).mono (le_of_eq (by ring))

def badLast (s : Finset ℤ) (f : ℤ → ℝ) (M N Z : ℝ) :=
  (triples s f (Z/(M*N))).filter fun t => ¬ Simple Z (Z^47/M^2) (f t.2.2)

theorem bad_last (hz : Threshold B Z) (hb : 6 ≤ B) (hm : Z^49 ≤ M) (hn : M ≤ N)
    (hs : s ⊆ dyad M) (hw : ∀ i ∈ s, Near (i*f i-b) (Z/N)) :
    ((badLast s f M N Z).card:ℝ) ≤ 2*M^3/(B*Z) := by
  have hp := zero_lt_one.trans_le (hz.marker hm)
  have hz' := zero_lt_one.trans_le hz.one
  have hb' := zero_lt_one.trans_le hz.constant
  let P (a x y : ℤ) := Para s f (Z/(M*N)) a x y ∧ ¬ Simple Z (Z^47/M^2) (f y)
  have ht (a : ℤ) (ha : a ∈ dyad M) :
      ∑ y ∈ dyad M, ∑ x ∈ dyad M, flag (P a x y) ≤ M^2/(B*Z) := by
    refine bad_pairs (b := b) (α := f a) (g := f) (f := f) hz hm ha le_rfl (P a) ?_
    intro y _ x _ hu
    have hu' : 6*Z ≤ B*Z := mul_le_mul_of_nonneg_right hb hz'.le
    exact ⟨(hw _ hu.1.2.2.1).mono (div_le_div₀ (by positivity) (by linarith) hp hn),hu.2,
      (hu.1.gate (hz.marker hm) hs hw).mono (div_le_div₀ (by positivity) hu' hp hn)⟩
  have he := sum_le_card_nsmul _ _ _ ht
  rw [nsmul_eq_mul] at he
  refine le_trans ?_ (he.trans ((mul_le_mul_of_nonneg_right (dyad_bound (hz.marker hm))
    (by positivity)).trans_eq (by ring)))
  have hh : badLast s f M N Z ⊆ (dyad M ×ˢ dyad M ×ˢ dyad M).filter
      fun t : Trip => P t.1 t.2.1 t.2.2 := by
    rintro ⟨a,x,y⟩ hu
    obtain ⟨hu,hbad⟩ := mem_filter.mp hu
    have h := mem_triples.mp hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hs h.1,mem_product.mpr
      ⟨hs h.2.1,hs h.2.2.1⟩⟩,h,hbad⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [← sum_flag,sum_product]
  exact le_of_eq (sum_congr rfl fun a _ => by rw [sum_product,sum_comm])

end Rows

end
end
end Complements
