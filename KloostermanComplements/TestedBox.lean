module

public import KloostermanComplements.DyadicVolume
public import KloostermanComplements.BoxCost
public import KloostermanComplements.BoxReplace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The independent box at arbitrary admissible scales -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}
variable {R T : ℕ} [NeZero R] [NeZero T] {d : Den}

structure Tested (h p R T : ℕ) (M N S C D Z Q r s t : ℝ) : Prop where
  regular : Resolution p M N S C
  tLower : M ≤ 800*T
  tUpper : T ≤ h
  left : Ready p R T D r
  middle : Ready p R T (D^2) s
  right : Ready p R T (D^4) t
  leftSmall : 16*M*r ≤ 1
  middleSmall : 16*M*s ≤ 1
  rightSmall : 16*M*t ≤ 1
  tests : ∀ q ∈ denominators D, Detection h M N S Z Q r q

omit [NeZero h] [NeZero p] [NeZero R] [NeZero T] in
theorem Tested.faces (hh : Tested h p R T M N S C D Z Q r s t)
    (he : d ∈ denBox D (D^2) (D^4)) : Faces p M N S C r s t d.1 d.2.1 d.2.2 := by
  obtain ⟨hq,hk,hl⟩ := mem_box.mp he
  exact ⟨hh.regular,(mem_den.mp hq).1,(mem_den.mp hk).1,(mem_den.mp hl).1,
    hh.leftSmall,hh.middleSmall,hh.rightSmall⟩

theorem Tested.bound (hh : Tested h p R T M N S C D Z Q r s t)
    (hl : Localized M N S V) (hu : UnitBound V) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := R) h T θ) V ≤
      chargeCost C * D^14 * S^3 * √(1/Z+arcEnergy M N S Q V) + 151007233/D := by
  refine (tilt_box θ hh.left hh.middle hh.right hu).trans (add_le_add_left ?_ _)
  refine (shifted_mean hh.left.width hh.middle.width hh.right.width R T D (D^2) (D^4) θ V).trans ?_
  refine charge_total hh.left.d hh.regular.constant hh.regular.scale ?_
  intro d hd
  have ha := hh.faces hd
  have hc := hh.tests _ (mem_box.mp hd).1
  exact (mean_cost ha hl hu).trans (mul_le_mul_of_nonneg_left
    (mean_volume hc hl hu hh.tUpper hh.tLower) ha.nn)

end Spectrum

end
end
end Complements
