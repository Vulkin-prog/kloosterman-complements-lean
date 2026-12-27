module

public import KloostermanComplements.DirichletRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Density of the hits forces a single integral level -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M D u v w : ℝ} {a b p q : ℤ} {s : Finset ℤ}

theorem level_count (hq : Approximates M u p q) (h : ∀ i ∈ s, Hits M u v w i)
    (ha : a ∈ s) :
    (s.card:ℝ) ≤ 288*M/(q:ℝ) + 576*M*w := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hm : 0 < M := by linarith [hq.upper]
  have hw := (h a ha).near.nonneg
  have hh : 1 ≤ 1+2*(q:ℝ)*w := le_add_of_nonneg_right (by positivity)
  have he : Ways s (level u v p q) (3*(1+2*(q:ℝ)*w)) := by
    refine FreeNumerator.count_inj (fun z : ℤ => z-level u v p q a) ?_
      (fun _ _ _ _ he => sub_left_inj.mp he) (Plane.axis_size hh)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [Plane.mem_axis,Int.cast_sub]
    linarith [level_width hq (h i hi) (h a ha)]
  refine (price h he (V := 6*(16*M/(q:ℝ))) (by positivity) ?_).trans_eq (by field_simp;ring)
  intro x _ t ht
  have hr := (one_le_div hp).mpr hq.upper
  have hu := separated (s := t) id hp hr (fun i hi =>
    (ht i hi).1.loc.trans (by rw [div_mul_cancel₀ _ hp.ne'];linarith))
    fun i hi j hj hn => (le_abs_self (q:ℝ)).trans (gap_of_dvd hn
      (level_dvd hq ((ht i hi).2.trans (ht j hj).2.symm)))
  exact hu.finish fun _ _ _ _ he => he

theorem level_den (hq : Approximates M u p q) (hm : 0 < M) (hd : 0 < D)
    (h : ∀ i ∈ s, Hits M u v w i) (hs : M/D ≤ s.card) (hw : 4096*D*w ≤ 1) :
    (q:ℝ) ≤ 1024*D := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast (div_pos hm hd).trans_le hs)
  have he := hs.trans (level_count hq h ha)
  have hh : 576*M*w ≤ M/(2*D) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hw hm.le]
  have hu : M/(2*D) ≤ 288*M/(q:ℝ) := by
    linarith [show M/(2*D) = M/D/2 by ring]
  rw [div_le_div_iff₀ (by positivity) hp] at hu
  exact le_of_mul_le_mul_left (by linarith [mul_pos hm hd]) hm

theorem common_level (hq : Approximates M u p q) (hd : (q:ℝ) ≤ 1024*D)
    (hw : 4096*D*w ≤ 1) (ha : Hits M u v w a) (hb : Hits M u v w b) :
    level u v p q a = level u v p q b := by
  have he := level_width hq ha hb
  by_contra hn
  have hh : 1 ≤ |(level u v p q a:ℝ)-level u v p q b| := by
    rw [← Int.cast_sub]
    exact_mod_cast (show 1 ≤ |level u v p q a-level u v p q b| from
      abs_pos.mpr (sub_ne_zero.mpr hn))
  linarith [mul_le_mul_of_nonneg_right hd ha.near.nonneg]

end Rows

end
end
end Complements
