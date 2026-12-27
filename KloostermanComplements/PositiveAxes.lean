module

public import KloostermanComplements.Periodic
public import KloostermanComplements.PositiveDen
public import KloostermanComplements.RowBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four ordered forms with positive denominators -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

theorem flip_det {A C : Point} (h : det A C ≠ 0) : det C A ≠ 0 := by
  rw [det_swap]
  exact neg_ne_zero.mpr h

theorem distinct4 {a b c d : Form} (hab : det a.num b.num ≠ 0)
    (hac : det a.num c.num ≠ 0) (had : det a.num d.num ≠ 0)
    (hbc : det b.num c.num ≠ 0) (hbd : det b.num d.num ≠ 0)
    (hcd : det c.num d.num ≠ 0) (i j : Fin 4) (hne : i ≠ j) :
    det (![a,b,c,d] i).num (![a,b,c,d] j).num ≠ 0 := by
  have hba := flip_det hab
  have hca := flip_det hac
  have hda := flip_det had
  have hcb := flip_det hbc
  have hdb := flip_det hbd
  have hdc := flip_det hcd
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | assumption

namespace Stamped
variable (h : Stamped w p e)

def fa := positiveForm (p.one.α w.a p.D) _ h.first.left_den
def fb := positiveForm (p.one.β w.a p.D) _ h.first.right_den
def fc := positiveForm (p.two.α w.a p.D) _ h.last.left_den
def fd := positiveForm (p.two.β w.a p.D) _ h.last.right_den
def forms : Fin 4 → Form := ![h.fb,h.fa,h.fc,h.fd]

include h

theorem distinct_axes (i j : Fin 4) (hne : i ≠ j) :
    det (h.forms i).num (h.forms j).num ≠ 0 := by
  have hab : det (p.one.α w.a p.D) (p.one.β w.a p.D) ≠ 0 := by
    rw [← h.tag1,← h.d];exact h.left.separate
  have hcd : det (p.two.α w.a p.D) (p.two.β w.a p.D) ≠ 0 := by
    rw [← h.tag2,← h.d'];exact h.right.separate
  have he := h.separate
  simp only [Packet.clash,parallel,not_or] at he
  exact distinct4 (a := h.fb) (b := h.fa) (c := h.fc) (d := h.fd)
    (positive_det _ _ (flip_det hab)) (positive_det _ _ he.1.2) (positive_det _ _ he.2.2)
    (positive_det _ _ he.1.1) (positive_det _ _ he.2.1) (positive_det _ _ hcd) i j hne

theorem forms_short (i : Fin 4) :
    size (h.forms i).num ≤ w.height^2 ∧ ((h.forms i).den:ℝ) ≤ w.height^2 := by
  have ht := w.hle (by decide : 5 ≤ 28)
  have hd := w.hle (by decide : 4 ≤ 28)
  fin_cases i
  · exact positive_bounds h.first.right_den (h.first.beta_bound.trans ht)
      (h.first.den'_bound.top.trans hd)
  · exact positive_bounds h.first.left_den (h.first.alpha_bound.trans ht)
      (h.first.den_bound.top.trans hd)
  · exact positive_bounds h.last.left_den (h.last.alpha_bound.trans ht)
      (h.last.den_bound.top.trans hd)
  · exact positive_bounds h.last.right_den (h.last.beta_bound.trans ht)
      (h.last.den'_bound.top.trans hd)

end Stamped

end Amplification

end
end
end Complements
