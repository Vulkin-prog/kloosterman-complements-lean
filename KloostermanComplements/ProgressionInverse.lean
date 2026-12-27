module

public import KloostermanComplements.ProgressionMean
public import KloostermanComplements.BadVertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An inverse estimate using only the horizontal frequency -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

def denominators (D : ℝ) : Finset ℤ := Icc 1 ⌊2048*D⌋

def offArcs (D r u : ℝ) := ∀ q ∈ denominators D, ¬ Near (q*u) r

variable {T R : ℕ} [NeZero R] [NeZero T] {D r u : ℝ} {q : ℤ}

theorem mem_den : q ∈ denominators D ↔ 0 < q ∧ (q:ℝ) ≤ 2048*D := by
  rw [denominators,mem_Icc,Int.le_floor]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

theorem den_card (hd : 1 ≤ D) : ((denominators D).card:ℝ) ≤ 2048*D := by
  rw [denominators,Int.card_Icc,add_sub_cancel_right]
  have hi : 0 ≤ ⌊2048*D⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hi]
  exact Int.floor_le _

theorem nearby_rows (hd : 1 ≤ D) (ht : 24*D ≤ T) (hr : 8192*D^2 ≤ R)
    (hw : 48*D^2/(T*R) ≤ r) (ho : offArcs D r u) (v : ℝ) :
    ((univ.filter fun i : Fin T => Near (u*index i+v) (D/R)).card:ℝ) < T/(2*D) := by
  let s := univ.filter fun i : Fin T => Near (u*index i+v) (D/R)
  have dp := zero_lt_one.trans_le hd
  have rp : (0:ℝ) < R := by exact_mod_cast NeZero.pos R
  have tp : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  have hs (i : ℤ) (hh : i ∈ s.image index) : Hits T u v (D/R) i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact ⟨(index_abs j).trans (by linarith),(mem_filter.mp hj).2⟩
  by_contra! hn
  have hn' : T/(2*D) ≤ ((s.image index).card:ℝ) := by
    rw [card_image_of_injective _ index_inj]
    exact hn
  have hx : 4096*(2*D)*(D/R) ≤ 1 := by field_simp;linarith
  obtain ⟨q,hq,hb,he⟩ := linear_return (by positivity) (by linarith) hx hn' hs
  exact ho q (mem_den.mpr ⟨hq,by linarith⟩) (he.mono ((le_of_eq (by ring)).trans hw))

theorem minor_mean (hd : 1 ≤ D) (ht : 24*D ≤ T) (hr : 8192*D^2 ≤ R)
    (hw : 48*D^2/(T*R) ≤ r) (ho : offArcs D r u) (v : ℝ) :
    (𝔼 i : Fin T, ‖progression R (u*index i+v)‖) ≤ 1/D := by
  have dp := zero_lt_one.trans_le hd
  have tp : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  let P (i : Fin T) := Near (u*index i+v) (D/R)
  let F (i : Fin T) := ‖progression R (u*index i+v)‖
  have he (i : Fin T) : F i ≤ flag (P i) + 1/(2*D) := by
    by_cases h : P i
    · rw [flag,ite_eq_left h]
      exact (progression_le _).trans (le_add_of_nonneg_right (by positivity))
    rw [flag,ite_eq_right h,zero_add]
    exact progression_minor dp h
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ tp]
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_add_distrib,sum_flag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (add_le_add_left (nearby_rows hd ht hr hw ho v).le _).trans_eq (by ring)

end Spectrum

end
end
end Complements
