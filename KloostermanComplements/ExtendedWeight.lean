module

public import KloostermanComplements.ComplementWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The common primitive mask in the extended square -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d r : ℕ}

namespace Data
variable (F : Data d r) [NeZero d] [Fact p.Prime]

def mask (p : ℕ) (x : Point) :=
  if primitive x then common p d F.k F.w x else 0

def signal (a b : ℤ) (s : Finset Point) (B : Frame p) (x : Point) :=
  if B.apply x ∈ s then F.main a b B x else 0

omit [NeZero d] [Fact p.Prime] in
theorem mask_bound (x : Point) : ‖F.mask p x‖ ≤ 1 := by
  unfold mask
  split <;> simp [common_norm]

theorem signal_bound (a b : ℤ) (s : Finset Point) (B : Frame p) (x : Point) :
    ‖F.signal a b s B x‖ ≤ 1 := by
  unfold signal
  split
  · exact F.main_bound _ _ _ _
  · simp

theorem signal_eq (a b : ℤ) {s : Finset Point} {B : Frame p} {x : Point}
    (h : B.apply x ∈ s) (hx : primitive (B.apply x)) :
    F.mask p x * F.signal a b s B x = common p d F.k F.w x * F.main a b B x := by
  rw [mask,ite_eq_left (B.primitive_of_apply hx),signal,ite_eq_left h]

theorem signal_zero (a b : ℤ) {s : Finset Point} {B : Frame p} {x : Point}
    (h : ¬ (B.apply x ∈ s ∧ primitive (B.apply x))) :
    F.mask p x * F.signal a b s B x = 0 := by
  by_cases hs : B.apply x ∈ s
  · by_cases hx : primitive x
    · have hp : project B.dir x = 0 := by
        by_contra he
        exact h ⟨hs,B.apply_primitive hx he⟩
      simp [signal,main,Frame.twist,hp]
    simp [mask,hx]
  simp [signal,hs]

theorem extend (a b : ℤ) (s : Finset Point) (B : Frame p) (L : ℝ) :
    ∑ x ∈ B.inputs L s, common p d F.k F.w x * F.main a b B x =
      ∑ x ∈ square L, F.mask p x * F.signal a b s B x := by
  trans ∑ x ∈ B.inputs L s, F.mask p x * F.signal a b s B x
  · exact sum_congr rfl fun x hx =>
      (F.signal_eq _ _ (B.mem_inputs.mp hx).2.1 (B.mem_inputs.mp hx).2.2).symm
  refine sum_subset (fun x hx => (B.mem_inputs.mp hx).1) fun x hx hn => ?_
  exact F.signal_zero _ _ fun h => hn (B.mem_inputs.mpr ⟨hx,h⟩)

theorem one_line {a b : ℤ} {T J S L : ℝ} {s : Finset Point}
    (he : a*d + b*p = (1:ℤ)) (ht : 0 < T)
    (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs : s ⊆ square S) (hS : (p:ℝ) ≤ S)
    (hl : 2*(2*J*√p)*S/p ≤ L) {B : Frame p} (hf : B.Fits (2*J*√p)) :
    ‖(∑ v ∈ B.points s, F.term v) -
      ∑ x ∈ square L, F.mask p x * F.signal a b s B x‖ ≤ 36*S^2/p * F.error J T := by
  rw [← F.extend,B.pull_sum hs hf hl,← sum_sub_distrib]
  refine (bounded_sum _ _ (F.error J T) fun x hx => ?_).trans
    (mul_le_mul_of_nonneg_right (B.count_inputs hs hf hl hS) (F.error_nonneg _ _))
  have hv := (B.mem_inputs.mp hx).2
  exact F.compare he hv.2 hf (ho _ (mem_visible.mpr hv)) ht

def groupError (W S T : ℝ) :=
  20736 * π * |((F.k*F.D:ℤ):ℝ)| * W^2*S^2/T^2

theorem compare_band {a b : ℤ} {T J S L W : ℝ} {s : Finset Point} {t : Finset (Frame p)}
    (he : a*d + b*p = (1:ℤ)) (ht : 0 < T)
    (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs : s ⊆ square S) (hS : (p:ℝ) ≤ S)
    (hl : 2*(2*J*√p)*S/p ≤ L) (hj : 0 < J) (hf : Frame.Band t F.l W J) :
    ‖(∑ B ∈ t, ∑ v ∈ B.points s, F.term v) -
      ∑ x ∈ square L, F.mask p x * ∑ B ∈ t, F.signal a b s B x‖ ≤ F.groupError W S T := by
  simp_rw [mul_sum]
  rw [sum_comm (s := square L),← sum_sub_distrib]
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hn := F.error_nonneg J T
  refine (bounded_sum _ _ (36*S^2/p * F.error J T) fun B hb =>
    F.one_line he ht ho hs hS hl (hf.fits B hb)).trans ?_
  refine (mul_le_mul_of_nonneg_right hf.card (by positivity)).trans_eq ?_
  unfold groupError error
  field_simp
  ring

end Data

end Plane

end
end
end Complements
