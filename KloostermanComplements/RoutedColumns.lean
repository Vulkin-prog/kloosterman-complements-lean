module

public import KloostermanComplements.NormalProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact finite grid sum for each prescribed residue of the second column -/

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

variable {d T : ℕ} {D : ℤ} {β : Residue d} {v w : Point} {R K L : ℝ}

def fiber (R : ℝ) (D : ℤ) (β : Residue d) (v : Point) :=
  (square R).filter fun w => det v w = D ∧ red d w = β

def compatible (D : ℤ) (β a : Residue d) := det a β = (D:ZMod d)

theorem necessary (h : w ∈ fiber R D β v) : compatible D β (red d v) := by
  obtain ⟨_,hd,hb⟩ := mem_filter.mp h
  rw [compatible,← hb,red_det,hd]

theorem column_lift_iff [NeZero d] :
    liftAt v (represent β) D d w ↔ det v w = D ∧ red d w = β := by
  rw [liftAt,← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff]
  simp [represent,red,Prod.ext_iff,eq_comm]

structure Route (D : ℤ) (β : Residue d) where
  w : Point → Point
  valid : ∀ v, primitive v →
    det v (w v) = D ∧ red d (w v) = completeRule D (fun _ => β) (red d v)

namespace Route
variable (U : Route D β)

def x (v : Point) := level d v (U.w v)
def atCell (c : Cell T) (v : Point) := sample d v (U.w v) c

theorem at_lift [NeZero d] (hv : primitive v) (ha : compatible D β (red d v)) :
    liftAt v (represent β) D d (U.w v) := by
  unfold compatible at ha
  obtain ⟨hl,hr⟩ := U.valid v hv
  exact column_lift_iff.mpr ⟨hl,by rw [hr,completeRule,ite_eq_left ha]⟩

variable [NeZero d]

def choose (D : ℤ) (β : Residue d) : Route D β :=
  let he := full_rule (fun x hx => rule_det D (fun _ => β) (x := x) hx)
  ⟨he.choose,he.choose_spec⟩

theorem grid_sum (T : ℕ) [NeZero T] (hv : primitive v)
    (hl : 0 < L) (hlv : L ≤ size v) (hk : 2*R/L/d ≤ K-2)
    (ha : compatible D β (red d v))
    (F : Point → ℂ) (hs : ∀ w, det v w = D → red d w = β → F w ≠ 0 → size w ≤ R) :
    ∑ w ∈ fiber R D β v, F w =
      ∑ c ∈ cells T K, F (U.atCell c v) * (kernel c.2 (U.x v):ℂ) := by
  have H := U.at_lift hv ha
  have HH (i : ℤ) : det v (lift d v (U.w v) i) = D ∧ red d (lift d v (U.w v) i) = β :=
    column_lift_iff.mp (lift_translate H i)
  apply distribute T K F (lift d v (U.w v)) (lift_inj hv _) (U.x v)
  · intro i hi
    have hw := hs _ (HH i).1 (HH i).2 hi
    rw [x,← lifted_level hv,level,abs_div,Nat.abs_cast]
    exact (div_le_div_of_nonneg_right (projected_bound hv.nonzero hl hlv hw)
      (by positivity)).trans hk
  · intro i hi
    exact mem_filter.mpr ⟨size_le.mp (hs _ (HH i).1 (HH i).2 hi),HH i⟩
  · intro w hw _
    obtain ⟨i,hi⟩ := lift_progression hv H (column_lift_iff.mpr (mem_filter.mp hw).2)
    exact ⟨i,hi.symm⟩

end Route

end Columns

end Plane

end
end
end Complements
