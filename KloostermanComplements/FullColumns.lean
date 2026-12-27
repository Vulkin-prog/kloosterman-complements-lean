module

public import KloostermanComplements.ContentSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A reduction of the full determinant sum to explicit estimates for each divisor -/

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
variable {N L₀ : ℝ}

def confined (L₀ N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∀ v w, det v w = D → originalValue F Q g v w ≠ 0 →
    L₀ ≤ size v ∧ size v ≤ N ∧ size w ≤ N

theorem confined.scaled (hv : confined L₀ N F Q D g) (hh : h ∈ D.natAbs.divisors) :
    supported N F (Q.multiple h) (D/(h:ℤ)) (rescale g h) h := by
  intro v w hd hn
  rw [← scale_value] at hn
  exact (hv _ _ ((scale_det hh).mpr hd) hn).2.2

theorem confined.away (hv : confined L₀ N F Q D g) (hh : h ∈ D.natAbs.divisors)
    (v : Point) (hn : partValue N F Q D g h v ≠ 0) : L₀/h ≤ size v := by
  obtain ⟨w,hw,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hp := Nat.pos_of_mem_divisors hh
  rw [← scale_value] at he
  have H := (hv _ _ ((scale_det hh).mpr (mem_filter.mp hw).2) he).1
  rw [size_multiple] at H
  exact (div_le_iff₀' (by positivity : 0 < (h:ℝ))).mpr H

theorem confined.box (hv : confined L₀ N F Q D g) {v w : Point} (hd : det v w = D)
    (hn : originalValue F Q g v w ≠ 0) : v ∈ square N ∧ w ∈ square N :=
  ⟨size_le.mp (hv _ _ hd hn).2.1,size_le.mp (hv _ _ hd hn).2.2⟩

theorem column_sum_bound {X : ℝ} (hD : D ≠ 0)
    (h : ∀ i ∈ D.natAbs.divisors, ‖∑ v ∈ visible (square (N/i)), partValue N F Q D g i v‖ ≤ X) :
    ‖columnSum N F Q D g‖ ≤ D.natAbs.divisors.card * X := by
  rw [column_split hD]
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h

variable [NeZero d] [NeZero T] [Fact p.Prime]

def perContent (Q : Quad p) (S δ K P E B A : ℝ) (M T d J : ℕ) :=
  4 * stepCost S δ K P E B (budget Q S A M (4+J) d) T d J

theorem split_bound (hh : h ∈ D.natAbs.divisors)
    (hconf : confined L₀ N F Q D g) (hg : unit g) (hf : ∀ f ∈ F, Face.low H f)
    (hS : N/h = S) (hL : L₀/h = L)
    (hc : controls S L R B T d (D/(h:ℤ))) (hb : 0 ≤ B)
    (hq : (Q.multiple h).Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hk : 1 ≤ K) (hm : Face.height S H K h d T ≤ M) (ha : 0 < A)
    (hn : 4*R*S ≤ M) (hw : width H L δ S (D/(h:ℤ)) d ≤ W) (hd : 0 < δ)
    (hp : 1 ≤ P) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P) (hK : 2*N/L/d ≤ K-2) :
    ‖∑ v ∈ visible (square (N/h)), partValue N F Q D g h v‖ ≤
      perContent (Q.multiple h) S δ K P E B A M T d F.card := by
  have hM : S ≤ M := by nlinarith [hq.large]
  rw [hS,perContent]
  refine four_pieces _ hM (L := L) (fun v _ hv => hL ▸ hconf.away hh v hv) ?_
  intro t hr hv
  exact fixed_content hc hb hq hs hl hr hv hf hk hm (hg.rescale_le h)
    ha hn hw hd hp hu he hK (hconf.scaled hh)

end Columns

end Plane

end
end
end Complements
