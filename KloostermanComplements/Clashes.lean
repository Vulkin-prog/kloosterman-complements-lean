module

public import KloostermanComplements.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding all cross-pair coincidences of directions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {a : Duo}

theorem count_clashes_at (ha : Selected w a) {s : Finset Duo}
    (h : ∀ i ∈ s, Coupled w (a,i) ∧ clash w (a,i)) :
    (s.card:ℝ) ≤ w.x^44*w.H^7 := by
  have hx := w.xp
  have hh := w.Hpos
  have he (i : Duo) (hi : i ∈ s) : Same w a i :=
    ⟨(h i hi).1.right,(h i hi).1.eq.symm⟩
  let C := w.x^43*w.H^7
  refine (FreeNumerator.count_or (fun i => i.1.1.p ∣ obstacle w a) (U := C) (L := C)
    ?_ ?_).trans ?_
  · exact count_factor (a := a) ha.obstacle_ne ha.cap_obstacle
      fun i hi => ⟨he i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  · rw [← card_image_of_injective _ (Prod.swap_injective (α := Link) (β := Link))]
    refine count_factor (a := a.swap) ha.obstacle_ne ha.cap_obstacle ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact ⟨(he i hi).swap,((h i hi).1.bad (h i hi).2).resolve_left hp⟩
  · rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right w.two (by unfold C;positivity)).trans_eq (by unfold C;ring)

theorem count_clashes {s : Finset Coupling}
    (h : ∀ i ∈ s, Coupled w i ∧ clash w i) :
    (s.card:ℝ) ≤ w.Y^2*w.L^3*w.x^737 := by
  have hx := w.xp
  have hh := w.Hpos
  have hd : ((selected w).card:ℝ) ≤ w.Y^2*w.x^63*w.L^3 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (double_bound w)
  refine (FreeNumerator.count_fibers_le Prod.fst (fun i hi => mem_selected.mpr (h i hi).1.left)
    hd (L := w.x^44*w.H^7) (by positivity) ?_).trans_eq (by unfold Setting.H;ring)
  intro z hz
  let t := s.filter (fun i => i.1 = z)
  have he (i : Coupling) (hi : i ∈ t) := (mem_filter.mp hi).2
  rw [← card_image_of_injOn (s := t) (f := Prod.snd)
    (fun i hi j hj hh => Prod.ext ((he i hi).trans (he j hj).symm) hh)]
  refine count_clashes_at (mem_selected.mp hz) ?_
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [← he j hj,Prod.mk.eta]
  exact h j (mem_filter.mp hj).1

def distinct (w : Setting) := (triples w).filter fun z => ¬ clash w z
def main (w : Setting) (F : ℤ → ℂ) := ∑ e ∈ distinct w, doubled (signalC F) e

theorem third_loss (w : Setting) (F : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) :
    ‖U w F‖ ≤ w.Y^2*w.L^3*w.x^737 + ‖main w F‖ := by
  have hh (z : Duo) : ‖signalC F z‖ ≤ 1 := by
    rw [signalC,mul_comm]
    exact norm_pair (hf _) (hf _)
  refine trim (s := triples w) (u := distinct w) (filter_subset _ _) _
    (fun _ _ => norm_pair (hh _) (hh _)) (count_clashes ?_)
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  exact ⟨mem_triples.mp hz,by_contradiction fun hc => hn (mem_filter.mpr ⟨hz,hc⟩)⟩

end Amplification

end
end
end Complements
