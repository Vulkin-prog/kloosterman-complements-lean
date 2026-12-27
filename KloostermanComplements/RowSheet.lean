module

public import KloostermanComplements.TubeSupport
public import KloostermanComplements.TentOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring integer rows to a cyclic cylinder -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
variable {F : ℤ → ZMod p → ℂ}

def derivative (g : ZMod p → ℂ) (θ : ZMod p) (m : ℤ) := deltaPlus g (θ*(m:ZMod p))

def sheet (h : ℕ) (s : Finset ℤ) (F : ℤ → ZMod p → ℂ) (z : Cylinder h p) :=
  if height z.1 ∈ s then F (height z.1) z.2 else 0

omit [NeZero h] [NeZero p] in
theorem derivative_unit (hg : UnitBound g) (θ : ZMod p) (m : ℤ) :
    UnitBound (derivative g θ m) := by
  intro x
  rw [derivative,pos_star,Pi.star_apply,norm_star]
  exact hg.diff _ _

omit [NeZero h] [NeZero p] in
theorem sheet_unit (h : ℕ) (hu : ∀ i ∈ s, UnitBound (F i)) : UnitBound (sheet h s F) := by
  intro z
  unfold sheet
  split
  · exact hu _ ‹_› _
  simp

omit [NeZero h] [NeZero p] in
theorem sheet_confined (h : ℕ) (hi : s ⊆ dyad M) (F : ℤ → ZMod p → ℂ) :
    confined M (sheet h s F) := by
  intro z hz
  exact hi (by by_contra hn;simp [sheet,hn] at hz)

omit [NeZero h] in
theorem sheet_ft (hi : height z ∈ s) (F : ℤ → ZMod p → ℂ) :
    row (sheet h s F) z = ft (F (height z)) := by simp [row,sheet,hi,funext_iff]

omit [NeZero h] in
theorem sheet_live (he : row (sheet h s F) z ξ ≠ 0) :
    height z ∈ s ∧ ft (F (height z)) ξ ≠ 0 := by
  have hh : height z ∈ s := by
    by_contra ht
    simp [row,sheet,ht,ft] at he
  rw [sheet_ft hh] at he
  exact ⟨hh,he⟩

theorem sum_height {E : Type*} [AddCommMonoid E] (hp : 0 < M) (hh : 4*M < h)
    (hi : s ⊆ dyad M) (G : ℤ → E) :
    (∑ z : ZMod h, if height z ∈ s then G (height z) else 0) = ∑ i ∈ s, G i := by
  rw [← sum_filter]
  exact sum_bij' (fun z _ => height z) (fun i _ => (i:ZMod h))
    (fun z hz => (mem_filter.mp hz).2)
    (fun i hi' => mem_filter.mpr ⟨mem_univ _,by rw [height_eq (hi hi') hp hh];exact hi'⟩)
    (fun _ _ => height_cast _) (fun _ hi' => height_eq (hi hi') hp hh) (fun _ _ => rfl)

theorem sheet_mean (hp : 0 < M) (hh : 4*M < h) (hi : s ⊆ dyad M)
    (F : ℤ → ZMod p → ℂ) (g : ZMod p → ℂ) (θ : ZMod p) :
    (𝔼 z, sheet h s F z*star (twin g θ 0 z)) =
      (∑ i ∈ s, 𝔼 x, F i x*star (derivative g θ i x))/(h:ℂ) := by
  rw [pairs,Fintype.expect_eq_sum_div_card,ZMod.card,← sum_height hp hh hi]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : height z ∈ s <;> simp [sheet,hz,twin,line,derivative,deltaPlus]

def tubeRow (g : ZMod p → ℂ) (θ : ZMod p) (r : ℝ) (f : ℤ → ℝ) (q : ℤ → ℤ) (i : ℤ) :=
  project r (f i) (q i) (derivative g θ i)

def gain (g : ZMod p → ℂ) (θ : ZMod p) (r : ℝ) (f : ℤ → ℝ) (q : ℤ → ℤ) (i : ℤ) :=
  captured r (f i) (q i) (derivative g θ i)

omit [NeZero h] in
theorem tubeRow_unit (hr : Width p r) (hg : UnitBound g) (θ : ZMod p) (f : ℤ → ℝ)
    (d : ℤ → ℤ) (i : ℤ) : UnitBound (tubeRow g θ r f d i) :=
  project_unit hr (derivative_unit hg θ i)

theorem gain_mean (hp : 0 < M) (hh : 4*M < h) (hi : s ⊆ dyad M)
    (g : ZMod p → ℂ) (θ : ZMod p) (r : ℝ) (f : ℤ → ℝ) (d : ℤ → ℤ) :
    ‖𝔼 z, sheet h s (tubeRow g θ r f d) z*star (twin g θ 0 z)‖ =
      (∑ i ∈ s, gain g θ r f d i)/(h:ℝ) := by
  rw [sheet_mean hp hh hi]
  have hi' : 0 ≤ ∑ i ∈ s, gain g θ r f d i := sum_nonneg fun _ _ => captured_nn ..
  simp only [tubeRow,project_correlation,← Complex.ofReal_sum,norm_div,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_natCast,gain]
  unfold gain at hi'
  rw [abs_of_nonneg hi']

omit [NeZero h] in
theorem tube_constant (hr : Width p r) (g : ZMod p → ℂ) (θ : ZMod p)
    (h : ℕ) (s : Finset ℤ) (f : ℤ → ℝ) (q : ℤ) :
    tube s f q (2*r) (sheet h s (tubeRow g θ r f (fun _ => q))) := by
  intro z ξ hz
  obtain ⟨hi,hj⟩ := sheet_live hz
  exact ⟨hi,(project_support hr hj).1⟩

end Products

end
end
end Complements
