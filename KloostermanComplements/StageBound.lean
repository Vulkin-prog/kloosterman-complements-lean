module

public import KloostermanComplements.CellMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite bound for all cells and residues at a fixed content -/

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

variable {S L R Y B A K H W δ P E : ℝ} {M n d T h p : ℕ} {D : ℤ} {s : Finset Point}
  {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p}

def stepCost (S δ K P E B V : ℝ) (T d J : ℕ) :=
  3*K*d*V + (d:ℝ)^2 * (3*K*T*(remote S δ T + (J+1:ℝ)*B) + J*(bandCost S P K E T/T))

theorem budget_nonneg [Fact p.Prime] (Q : Quad p) (S : ℝ) (ha : 0 < A) (M n d : ℕ) :
    0 ≤ budget Q S A M n d := by
  have hh := zero_le_one.trans (one_le_overhead M)
  have hg : 0 ≤ gowersNorm 3 (Q.f 0) := gowersNorm_nonneg 2 _
  unfold budget Quad.base
  positivity

variable [NeZero d] [NeZero T]

theorem total_face_cost (hi : s ⊆ square S) (hs : 1 ≤ S) (hb : 0 ≤ B)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P)
    (h : ℕ) (F : Finset Face) :
    ∑ c ∈ cells T K, ∑ f ∈ F, faceCost s W B h d c f ≤
      F.card * (bandCost S P K E T/T + 3*K*T*B) := by
  rw [sum_comm]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun f _ => ?_)) (nsmul_eq_mul _ _).le
  simp only [faceCost,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  exact add_le_add (div_le_div_of_nonneg_right (total_bands hi hs hp hk hu he f h)
    (by positivity)) (mul_le_mul_of_nonneg_right (cells_size hk) hb)

theorem stage_sum [Fact p.Prime] (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (hk : 1 ≤ K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (hn : 4*R*S ≤ M)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (hp : 1 ≤ P) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P) :
    ‖∑ c ∈ cells T K, ∑ β, cellSum s F Q D g h c β‖ ≤
      stepCost S δ K P E B (budget Q S A M (n+F.card) d) T d F.card := by
  have hT : (T:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have hV := budget_nonneg Q S ha M (n+F.card) d
  have ht := cells_size (T := T) hk
  have hR : 0 ≤ remote S δ T := by unfold remote; positivity
  have hsum := total_face_cost hr.inside hs hb hp hk hu he h F
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun c hct =>
    combined_cell hc hb hq hs hl hr hv hf hct hm hg ha hn hw hd)).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul]
  have hmain := mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (d:ℝ)*budget Q S A M (n+F.card) d / T)
  have herror := add_le_add (add_le_add (mul_le_mul_of_nonneg_right ht hR) hsum)
    (mul_le_mul_of_nonneg_right ht hb)
  refine (add_le_add hmain (mul_le_mul_of_nonneg_left herror (sq_nonneg _))).trans_eq ?_
  unfold stepCost
  field_simp
  ring

end Columns

end Plane

end
end
end Complements
