module

public import KloostermanComplements.InvariantFactors
public import KloostermanComplements.FrameCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eliminating two linear forms on a dyadic interval without wraparound -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}

def track (h T : ℕ) (θ : ZMod p) (e : Fin T) : Cylinder h p :=
  baseLine h θ (index e)

def line (g : ZMod p → ℂ) (θ : ZMod p) (z : Cylinder h p) :=
  g (z.2+θ*(height z.1:ZMod p))

def confined (M : ℝ) (V : Cylinder h p → ℂ) :=
  ∀ z, V z ≠ 0 → height z.1 ∈ dyad M

def twin (g : ZMod p → ℂ) (θ θ' : ZMod p) (z : Cylinder h p) :=
  line g θ z * star (line g θ' z)

theorem track_eq (h : ℕ) (θ : ZMod p) (s : Fin T × Fin T) :
    step (track h T θ) s = ((gap s:ZMod h),-θ*(gap s:ZMod p)) := by
  rw [step,track,track,← map_sub];rfl

theorem height_step (ht : (T:ℝ) ≤ M) (hh : 4*M < h) {z : ZMod h}
    (hi : height z ∈ dyad M) (s : Fin T × Fin T) :
    height (z+(gap s:ZMod h)) = height z + gap s := by
  have he := abs_le.mp (index_delta s.2 s.1)
  change -(T:ℝ) ≤ (gap s:ℝ) ∧ (gap s:ℝ) ≤ T at he
  have hl : (0:ℝ) ≤ ((height z+gap s:ℤ):ℝ) := by
    rw [Int.cast_add];linarith [(mem_dyad.mp hi).1]
  have hu : ((height z+gap s:ℤ):ℝ) < h := by
    rw [Int.cast_add];linarith [(mem_dyad.mp hi).2]
  rw [show z+(gap s:ZMod h) = ((height z+gap s:ℤ):ZMod h) by rw [Int.cast_add,height_cast]]
  have ha : 0 ≤ height z+gap s := by exact_mod_cast hl
  have hb : height z+gap s < (h:ℤ) := by exact_mod_cast hu
  generalize height z+gap s = i at ha hb ⊢
  lift i to ℕ using ha
  rw [height,Int.cast_natCast,ZMod.val_natCast_of_lt (by exact_mod_cast hb)]

theorem line_fixed (ht : (T:ℝ) ≤ M) (hh : 4*M < h) (hl : confined M V)
    (θ : ZMod p) (g : ZMod p → ℂ) : fixedAlong (track h T θ) V (line g θ) := by
  intro z hz s
  rw [track_eq]
  simp only [line,Prod.fst_add,Prod.snd_add,height_step ht hh (hl z hz),Int.cast_add]
  congr 1;ring

omit [NeZero h] in
theorem line_unit (hg : UnitBound g) (θ : ZMod p) :
    UnitBound (line (h := h) g θ) := fun _ => hg _

theorem twin_bound [NeZero p] [NeZero T] (ht : (T:ℝ) ≤ M) (hh : 4*M < h)
    (hl : confined M V) (hg : UnitBound g) (θ θ' : ZMod p) :
    ‖𝔼 z, V z*star (twin g θ θ' z)‖^4 ≤ two (track h T θ') (track h T θ) V := by
  have ha : UnitBound (fun z : Cylinder h p => star (line g θ z)) := by
    intro z;rw [norm_star];exact line_unit hg θ z
  have hf : fixedAlong (track h T θ) V (fun z => star (line g θ z)) :=
    fun z hz s => congrArg star (line_fixed ht hh hl θ g z hz s)
  refine le_trans (le_of_eq ?_) (two_peel (line_unit hg θ') ha (line_fixed ht hh hl θ' g) hf)
  simp only [twin,star_mul,star_star,mul_assoc]

end Products

end
end
end Complements
