module

public import KloostermanComplements.ReadWeights
public import KloostermanComplements.WholeBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Each label contributes exactly one sum of the column lemma -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}
variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ}

def summands (w : Setting) (p : Packet) :=
  ((square (w.height*w.Y)) ×ˢ (square (w.height*w.Y))).filter fun u => det u.1 u.2 = -p.D

def mass (w : Setting) (p : Packet) (F : ℤ → ℂ) :=
  ∑ e ∈ fiber w p, doubled (signalC F) e

theorem Stamped.summand (h : Stamped w p e) : frame w e ∈ summands w p := by
  obtain ⟨_,hb,hx⟩ := h.left.in_range
  refine mem_filter.mpr ⟨mem_product.mpr ⟨size_le.mp hb,size_le.mp hx⟩,?_⟩
  rw [det_swap]
  exact congrArg Neg.neg h.surface

theorem flatten_column (w : Setting) (p : Packet) (Q : Quad P) :
    columnSum (w.height*w.Y) (p.cuts w) Q (-p.D) (restriction w p) =
      ∑ u ∈ summands w p, originalValue (p.cuts w) Q (restriction w p) u.1 u.2 := by
  rw [summands,sum_filter,sum_product,columnSum]
  exact sum_congr rfl fun v _ => by rw [Plane.Columns.inner,sum_filter]

theorem Stamped.column (h : Stamped w p e) (hf : Model w.M F f) :
    mass w p F = columnSum (w.height*w.Y) (p.cuts w) (h.quad hf) (-p.D) (restriction w p) := by
  rw [flatten_column]
  refine sum_of_injOn (frame w) (fun _ hi _ hj he =>
    (mem_fiber.mp hi).inject (mem_fiber.mp hj) he) (fun _ hi => (mem_fiber.mp hi).summand) ?_ ?_
  · intro u hu hn
    by_contra he
    have hd : volume u = p.D := by
      rw [volume,det_swap,(mem_filter.mp hu).2,neg_neg]
    obtain ⟨z,hz,hf'⟩ := support_of_ne _ hd he
    exact hn ⟨z,mem_fiber.mpr hz,hf'⟩
  · intro y hy
    have hh := mem_fiber.mp hy
    rw [originalValue,ite_eq_left hh.in_cuts,hh.coeff,one_mul,h.read_weight hf hh]

theorem packet_sum (w : Setting) (F : ℤ → ℂ) :
    main w F = ∑ p ∈ packets w, mass w p F := by
  exact (sum_fiberwise_of_maps_to (t := packets w)
    (fun _ hi => mem_image_of_mem (packet w) hi) (doubled (signalC F))).symm

end Amplification

end
end
end Complements
