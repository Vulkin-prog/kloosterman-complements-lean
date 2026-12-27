module

public import KloostermanComplements.TrimDoubles
public import KloostermanComplements.MinorSize
public import KloostermanComplements.MatrixRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The third square on the two actual columns -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Coupling := Duo × Duo

def finishWeight (F : ℤ → ℂ) (v : Frame) := F v.2.1 * conj (F v.2.2)
def signalC (F : ℤ → ℂ) (z : Duo) := conj (F z.1.2.m)*F z.2.2.m
def triples (w : Setting) := matching (selected w) (matrix w)
def U (w : Setting) (F : ℤ → ℂ) := ∑ e ∈ triples w, doubled (signalC F) e

structure Coupled (w : Setting) (e : Coupling) : Prop where
  left : Selected w e.1
  right : Selected w e.2
  eq : matrix w e.1 = matrix w e.2

variable {w : Setting} {z : Duo} {e : Coupling}

@[simp] theorem mem_triples : e ∈ triples w ↔ Coupled w e := by
  rw [triples,mem_matching,mem_selected,mem_selected]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.left,h.right,h.eq⟩⟩

theorem Selected.surface (h : Selected w z) : Surface w (matrix w z) := by
  refine ⟨h.first.left.m,h.last.left.m,?_,h.minor_size,h.ne⟩
  change |(companion w z.1:ℝ)| ≤ _
  rw [abs_of_pos (by exact_mod_cast h.first.companion_pos)]
  exact h.first.companion_size.2

theorem matrix_card (w : Setting) :
    (((selected w).image (matrix w)).card:ℝ) ≤ w.Y^2*w.x^36*w.L^2 := by
  refine frame_bound (w := w) ?_
  intro m hm
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  exact (mem_selected.mp hz).surface

theorem square_three (w : Setting) (F : ℤ → ℂ) (hf : ∀ m, ‖F m‖ ≤ 1) :
    ‖V w F‖^2 ≤ w.Y^2*w.x^36*w.L^2*‖U w F‖ := by
  have hh : V w F = ∑ z ∈ selected w, finishWeight F (matrix w z)*signalC F z := by
    refine sum_congr rfl fun z _ => ?_
    simp only [finishWeight,matrix,X,signalC,doubled,signalB,map_mul,starRingEnd_self_apply];ring
  rw [hh]
  exact square_by (matrix w) (fun _ hi => mem_image_of_mem _ hi) (matrix_card w)
    (finishWeight F) (fun _ => norm_pair (hf _) (hf _)) _

end Amplification

end
end
end Complements
