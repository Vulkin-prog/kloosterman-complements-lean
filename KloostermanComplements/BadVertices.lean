module

public import KloostermanComplements.IncidenceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An incidence bound with all rational rows removed -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

def Simple (Z W t : ℝ) :=
  ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ Z^37 ∧ Near (q*t) W

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_le (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 := by
  unfold flag
  split <;> simp

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · simp [flag,hp,h hp]
  · simpa only [flag,ite_eq_right hp] using (flag_le Q).1

theorem sum_flag {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ s, flag (P i) = ((s.filter P).card:ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [flag,h]

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}
variable {C W : ℝ}

theorem Threshold.marker (hz : Threshold C Z) (hm : Z^49 ≤ M) :
    1 ≤ M := (one_le_pow₀ hz.one).trans hm

theorem bad_pairs (hz : Threshold C Z) (hm : Z^49 ≤ M)
    (ha : a ∈ dyad M) (hW : Z^47/M^2 ≤ W)
    (P : ℤ → ℤ → Prop) (h : ∀ y ∈ dyad M, ∀ x ∈ dyad M, P x y →
      Near (y*f y-b) (C*Z/M) ∧ ¬ Simple Z W (f y) ∧
        Near (cross a α x y (f y) (g x)) (C*Z/M)) :
    (∑ y ∈ dyad M, ∑ x ∈ dyad M, flag (P x y)) ≤ M^2/(C*Z) := by
  let A (y : ℤ) := (dyad M).filter fun x => P x y
  let r := (dyad M).filter fun y => (A y).Nonempty
  have hh (y : ℤ) (hy : y ∈ r) : Near (y*f y-b) (C*Z/M) ∧ ¬ Simple Z W (f y) := by
    obtain ⟨hy,x,hx⟩ := mem_filter.mp hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨(h y hy x hx he).1,(h y hy x hx he).2.1⟩
  have he : (∑ y ∈ dyad M, ∑ x ∈ dyad M, flag (P x y)) = ∑ y ∈ r, ((A y).card:ℝ) := by
    rw [show (∑ y ∈ dyad M, ∑ x ∈ dyad M, flag (P x y)) =
      ∑ y ∈ dyad M, ((A y).card:ℝ) from sum_congr rfl fun _ _ => sum_flag _ _]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro y hy hn
    have hu : ¬ (A y).Nonempty := fun ht => hn (mem_filter.mpr ⟨hy,ht⟩)
    simp [not_nonempty_iff_eq_empty.mp hu]
  rw [he]
  by_contra! hbig
  have hu : Graph M (C*Z) a α b f g r A :=
    ⟨hz.geometry hm,ha,filter_subset _ _,fun _ _ => filter_subset _ _,fun i hi => (hh i hi).1,
      fun i hi j hj => (h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2.2,
      hbig.le⟩
  obtain ⟨t,ht,hn,k,hk,hb,hr⟩ := hu.strong hz
  have hc := zero_lt_one.trans_le hz.constant
  have hp := zero_lt_one.trans_le hz.one
  have hpos := hu.mp
  have hne : t.Nonempty := card_pos.mp
    (by exact_mod_cast (show 0 < M/(10^7*C^5*Z^5) by positivity).trans_le hn)
  obtain ⟨y,hy⟩ := hne
  exact (hh y (ht hy)).2 ⟨k,hk,hb,(hr y hy).mono hW⟩

end Rows

end
end
end Complements
