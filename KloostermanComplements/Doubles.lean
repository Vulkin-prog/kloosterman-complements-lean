module

public import KloostermanComplements.TrimLinks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second Cauchy inequality and ordered pairs of retained links -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Duo := Link × Link

def doubles (w : Setting) := matching (retained w) fixed
def signalB (F : ℤ → ℂ) (e : Link) := F e.1.m * conj (F e.2.m)
def fixedWeight (γ : ℤ → ℂ) (u : ℤ × ℤ × ℤ) := γ u.1 * conj (γ u.2.1)

structure Twice (w : Setting) (z : Duo) : Prop where
  first : Good w z.1
  last : Good w z.2
  eq : fixed z.1 = fixed z.2

variable {w : Setting} {z : Duo}

@[simp] theorem mem_doubles : z ∈ doubles w ↔ Twice w z := by
  rw [doubles,mem_matching,mem_retained,mem_retained]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.first,h.last,h.eq⟩⟩

namespace Twice
variable (h : Twice w z)
include h

theorem q : z.1.1.q = z.2.1.q := (Prod.mk.inj h.eq).1
theorem Q : z.1.2.q = z.2.2.q := (Prod.mk.inj (Prod.mk.inj h.eq).2).1
theorem ell : z.1.2.p = z.2.2.p := (Prod.mk.inj (Prod.mk.inj h.eq).2).2

theorem swap : Twice w z.swap := ⟨h.last,h.first,h.eq.symm⟩

end Twice

theorem double_bound (w : Setting) :
    ((doubles w).card:ℝ) ≤ w.Y^2*w.x^63*w.L^3 := by
  have hx := w.xp
  have hl := w.Lpos
  refine (FreeNumerator.count_fibers_le Prod.fst ?_ (retained_card w)
    (L := w.x^25*w.L) (by positivity) ?_).trans_eq (by ring)
  · exact fun _ h => (mem_matching.mp h).1
  intro a _
  let u := (doubles w).filter (fun z => z.1 = a)
  have he (z : Duo) (hz : z ∈ u) : Twice w z ∧ z.1 = a :=
    ⟨mem_doubles.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have hh : (u.card:ℝ) ≤ ((u.image Prod.snd).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card_of_injOn Prod.snd (fun _ hi => mem_image_of_mem _ hi)
      (fun i hi j hj hh => Prod.ext ((he i hi).2.trans (he j hj).2.symm) hh))
  refine hh.trans (count_fixed (w := w) a ?_)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hz,ha⟩ := he z hz
  exact ⟨⟨hz.last.toLinked,hz.last.diff⟩,hz.eq.symm.trans (congrArg fixed ha)⟩

theorem second_square (w : Setting) (F γ : ℤ → ℂ) (hg : ∀ q, ‖γ q‖ ≤ 1) :
    ‖W w F γ‖^2 ≤ w.Y^2*w.x^13*w.L*‖∑ z ∈ doubles w, doubled (signalB F) z‖ := by
  have hh : W w F γ = ∑ e ∈ retained w, fixedWeight γ (fixed e)*signalB F e := by
    refine sum_congr rfl fun e _ => ?_
    simp only [fixedWeight,fixed,signalB,doubled,signalA,map_mul];ring
  rw [hh]
  have hu := ways_fixed (w := w) (s := retained w) fun _ hi => (mem_retained.mp hi).toLinked
  exact square_by fixed (fun _ hi => mem_image_of_mem _ hi) hu (fixedWeight γ)
    (fun _ => norm_pair (hg _) (hg _)) _

end Amplification

end
end
end Complements
