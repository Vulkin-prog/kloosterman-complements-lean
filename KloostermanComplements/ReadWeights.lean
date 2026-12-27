module

public import KloostermanComplements.PositiveAxes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading dyadic integer arguments as field elements -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Model {P : ℕ} (M : ℝ) (F : ℤ → ℂ) (f : ZMod P → ℂ) : Prop where
  lower : 10*M < P
  upper : (P:ℝ) < 20000*M
  unit : ∀ i, ‖f i‖ ≤ 1
  agree : ∀ i ∈ dyad M, f i = F i

variable {P : ℕ} {F : ℤ → ℂ} {f : ZMod P → ℂ} {j : ℤ} {M : ℝ}

theorem centered_field (h : Model M F f) (hj : j ∈ dyad M) :
    2*|j| < (P:ℤ) := by
  obtain ⟨hl,hu⟩ := mem_dyad.mp hj
  have hp : 0 < (j:ℝ) := by linarith
  have h1 : (2:ℝ)*|(j:ℝ)| < (P:ℝ) := by rw [abs_of_pos hp];linarith [h.lower]
  exact_mod_cast h1

def barred (f : ZMod P → ℂ) := fun i => conj (f i)

theorem read_field (h : Model M F f) (hj : j ∈ dyad M)
    {A : Form} {v : Point} (he : A.value v = j) :
    A.read f (dot A.num v) = F j := by
  rw [A.read_integer f he,ite_eq_left (centered_field h hj),h.agree j hj]

theorem read_bar (h : Model M F f) (hj : j ∈ dyad M)
    {A : Form} {v : Point} (he : A.value v = j) :
    A.read (barred f) (dot A.num v) = conj (F j) := by
  rw [A.read_integer (barred f) he,ite_eq_left (centered_field h hj)]
  simp only [barred,h.agree j hj]

variable {w : Setting} {p : Packet} {e y : Coupling} {u : Frame}

namespace Stamped
variable (h : Stamped w p e) (hf : Model w.M F f)

def quad : Quad P :=
  ⟨h.forms,![f,barred f,f,barred f],by
    intro i x
    have hu := hf.unit x
    fin_cases i <;> first | exact hu | exact (show ‖conj (f x)‖ ≤ 1 by rw [RCLike.norm_conj];exact hu)⟩

include h

theorem read_a (hy : Stamped w p y) : h.fa.value (frame w y).1 = y.1.1.2.m := by
  refine positive_value h.first.left_den ?_
  rw [← hy.tag1,← hy.d]
  exact hy.left.axes.1

theorem read_b (hy : Stamped w p y) : h.fb.value (frame w y).1 = y.1.2.2.m := by
  refine positive_value h.first.right_den ?_
  rw [← hy.tag1,← hy.d]
  exact hy.left.axes.2

theorem read_c (hy : Stamped w p y) : h.fc.value (frame w y).1 = y.2.1.2.m := by
  refine positive_value h.last.left_den ?_
  rw [← hy.tag2,← hy.d',frame,hy.eq]
  exact hy.right.axes.1

theorem read_d (hy : Stamped w p y) : h.fd.value (frame w y).1 = y.2.2.2.m := by
  refine positive_value h.last.right_den ?_
  rw [← hy.tag2,← hy.d',frame,hy.eq]
  exact hy.right.axes.2

include hf

theorem heights : Heights (h.quad hf) w.height :=
  ⟨fun i => (h.forms_short i).1,fun i => (h.forms_short i).2,h.distinct_axes⟩

theorem read_weight (hy : Stamped w p y) :
    (h.quad hf).weight (frame w y).1 = doubled (signalC F) y := by
  have ha := read_bar hf hy.left.first.right.m (h.read_a hy)
  have hb := read_field hf hy.left.last.right.m (h.read_b hy)
  have hc := read_field hf hy.right.first.right.m (h.read_c hy)
  have hd := read_bar hf hy.right.last.right.m (h.read_d hy)
  simp only [Quad.weight,factor,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change h.fb.read f (dot h.fb.num (frame w y).1) *
    (h.fa.read (barred f) (dot h.fa.num (frame w y).1) *
    (h.fc.read f (dot h.fc.num (frame w y).1) *
      h.fd.read (barred f) (dot h.fd.num (frame w y).1))) = _
  rw [ha,hb,hc,hd]
  simp only [doubled,signalC,map_mul,starRingEnd_self_apply]
  ring

end Stamped

end Amplification

end
end
end Complements
