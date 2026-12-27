module

public import KloostermanComplements.RebuildLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The periodic transfer produces the same label on the target matrix -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}
variable {y : Duo} {d : ℕ}

theorem minor_volume (w : Setting) (z : Duo) : minor w z = volume (matrix w z) := rfl

theorem Selected.same_label (hz : Selected w z) (hy : Twice w y)
    (hd : minor w y = minor w z) (ht : tag w y = tag w z) : Selected w y := by
  have hn := ne_of_eq_of_ne hd hz.ne
  have hs : det (axisA w y) (axisB w y) ≠ 0 := by
    rw [axisA,axisB,ht,hd]
    exact hz.separate
  exact ⟨hy,hd.symm ▸ hz.large,sub_ne_zero.mpr
    ((rows_independent w.ne hy.first.right.ppos.ne' hn hy.first.rnz hy.last.rnz
      hy.first.right.qpos.ne' hy.recover_Q hy.first.offset_identity hy.lower_offset).mp hs)⟩

structure Moved (w : Setting) (z : Duo) (u : Frame) (t : Values) : Prop where
  mem : Selected w z
  det : volume u = minor w z
  reads : Fits w (minor w z) (tag w z) u t
  box : Ranges w u t
  mod : Congruent ((tag w z).tests w.a) (matrix w z) u (values z) t

theorem Moved.left (h : Moved w z u t) :
    Transfer w z.1 ((tag w z).tests w.a) t.q t.Q u.2.1 u.1.1 t.n t.t :=
  ⟨first_mod (tag w z) w.a,h.reads.first_line h.mem.valid h.det,h.mod.q,h.mod.Q,h.mod.m,
    h.mod.b,h.mod.left,h.box.q,h.box.Q,h.box.m,h.box.n,h.box.left⟩

theorem Moved.right (h : Moved w z u t) :
    Transfer w z.2 ((tag w z).tests w.a) t.q t.Q u.2.2 u.1.2 t.n' t.t' := by
  refine ⟨?_,?_,?_,?_,h.mod.m',h.mod.b',h.mod.right,h.box.q,h.box.Q,h.box.m',h.box.n',
    h.box.right⟩
  · rw [← h.mem.ell];exact last_mod (tag w z) w.a
  · rw [← h.mem.ell];exact h.reads.last_line h.mem.valid h.det
  · rw [← h.mem.q];exact h.mod.q
  · rw [← h.mem.Q];exact h.mod.Q

theorem Moved.rebuild (h : Moved w z u t) :
    ∃ y, Selected w y ∧ matrix w y = u ∧ tag w y = tag w z := by
  let y : Duo := (relink z.1 t.q t.Q u.2.1 t.n t.t,relink z.2 t.q t.Q u.2.2 t.n' t.t')
  have hy : Twice w y :=
    ⟨h.left.good h.mem.first,h.right.good h.mem.last,Prod.ext rfl (Prod.ext rfl h.mem.ell)⟩
  have hu : matrix w y = u := Prod.ext (Prod.ext (h.left.companion_eq h.mem.first)
     (h.right.companion_eq h.mem.last)) rfl
  have hd : minor w y = minor w z := by rw [minor_volume,hu,h.det]
  have ht : tag w y = tag w z :=
    Tag.ext rfl (h.left.mark_eq h.mem.first) (h.right.mark_eq h.mem.last)
  exact ⟨y,h.mem.same_label hy hd ht,hu,ht⟩

theorem Selected.transport (h : Selected w z) (hp : (tag w z).period w.a (minor w z) ∣ (d:ℤ))
    (hs : Shift d (matrix w z) u) (hd : volume u = minor w z)
    (hi : Plane.Columns.inside ((tag w z).faces w (minor w z)) u.1 u.2) :
    ∃ y, Selected w y ∧ matrix w y = u ∧ tag w y = tag w z := by
  obtain ⟨t,ht,he⟩ := h.fits.move hs hp
  have hm : Moved w z u t := ⟨h,hd,ht,(ht.intervals h.valid).mp hi,he⟩
  exact hm.rebuild

end Amplification

end
end
end Complements
