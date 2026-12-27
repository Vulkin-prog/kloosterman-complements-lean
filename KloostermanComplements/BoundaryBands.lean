module

public import KloostermanComplements.ColumnFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convex strips containing every near change of a face -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L δ H W : ℝ} {d h T : ℕ} {D : ℤ} {β : Residue d}
  {U : Route D β} {v w : Point} {s : Finset Point} {c : Cell T}
  {F : Finset Face} {f : Face}

def Face.close (W : ℝ) (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :=
  f.b ≠ 0 ∧ |f.predicted h d c v - f.k| ≤ W

def band (s : Finset Point) (W : ℝ) (h d : ℕ) (c : Cell T) (f : Face) :=
  s.filter (f.close W h d c)

theorem band_subset (W : ℝ) (h d : ℕ) (c : Cell T) (f : Face) :
    band s W h d c f ⊆ s := filter_subset _ _

theorem Face.band_formula [NeZero T] (hf : f.b ≠ 0) :
    band s W h d c f =
    below (below s (f.row h d c) (⌊(T:ℝ)*(W+f.k)⌋+1))
      ((-1:ℤ) • f.row h d c) (⌊(T:ℝ)*(W-f.k)⌋+1) := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  ext x
  rw [band,mem_filter,below,mem_filter,below,mem_filter,Face.close,
    and_iff_right hf,abs_le,Int.lt_add_one_iff,Int.le_floor,Int.lt_add_one_iff,Int.le_floor,
    dot_scale_row,neg_one_mul,Int.cast_neg,Face.row_real,← mul_neg,
    mul_le_mul_iff_right₀ ht,mul_le_mul_iff_right₀ ht]
  rw [and_assoc]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem band_filled [NeZero T] (hs : Filled s) : Filled (band s W h d c f) := by
  by_cases hf : f.b ≠ 0
  · rw [Face.band_formula hf]
    exact clip_filled (clip_filled hs _ _) _ _
  intro x hx
  exact (hf (mem_filter.mp hx).2.1).elim

def width (H L δ S : ℝ) (D : ℤ) (d : ℕ) :=
  2*H*|(D:ℝ)|/L + d*δ*(2*H*S)

theorem Face.stable [NeZero d] [NeZero T] (hv : primitive v) (hl : 0 < L)
    (hlv : L ≤ size v) (hs : size v ≤ S) (hf : Face.low H f)
    (he : |residual c.2 (U.x v)| ≤ δ) (hw : width H L δ S D d ≤ W)
    (hfar : ¬ f.close W h d c v) :
    f.contains ((h:ℤ) • v) (U.atCell c v) ↔ f.passes h d c v := by
  rw [Face.test_real,Face.passes_real]
  by_cases hz : f.b = 0
  · simp [Face.predicted,hz,dot]
  have Hx : W < |f.predicted h d c v - f.k| :=
    lt_of_not_ge (fun hh => hfar ⟨hz,hh⟩)
  have hy : |((dot f.b (U.atCell c v):ℤ):ℝ) - d*center c*((dot f.b v:ℤ):ℝ)| ≤ W :=
    (replacement hv hl hlv hs hf.2 (U.valid v hv).1 (c := c) he).trans hw
  unfold Face.predicted at *
  rw [abs_le] at hy
  rcases lt_abs.mp Hx with hh|hh <;> constructor <;> intro <;> linarith

theorem unchanged [NeZero d] [NeZero T] (hv : primitive v) (hl : 0 < L)
    (hlv : L ≤ size v) (hs : size v ≤ S) (hf : ∀ f ∈ F, Face.low H f)
    (he : |residual c.2 (U.x v)| ≤ δ) (hw : width H L δ S D d ≤ W)
    (hfar : ∀ f ∈ F, ¬ f.close W h d c v) :
    inside F ((h:ℤ) • v) (U.atCell c v) ↔ test F h d c v :=
  forall_congr' fun f => forall_congr' fun hF =>
    Face.stable hv hl hlv hs (hf f hF) he hw (hfar f hF)

end Columns

end Plane

end
end
end Complements
