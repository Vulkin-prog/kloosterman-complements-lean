module

public import KloostermanComplements.StageBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact decomposition and a bound for one first-column content -/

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
variable {N : ℝ} {β : Residue d} {v w : Point}

def pairValue (F : Finset Face) (Q : Quad p) (g : Residue d → Residue d → ℂ) (h : ℕ)
    (v w : Point) :=
  if inside F ((h:ℤ) • v) w then g (red d v) (red d w) * Q.weight v else 0

def sectionValue (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (h : ℕ) (v : Point) :=
  ∑ w ∈ square N with det v w = D, pairValue F Q g h v w

def supported (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (h : ℕ) :=
  ∀ v w, det v w = D → pairValue F Q g h v w ≠ 0 → size w ≤ N

variable [NeZero d] [NeZero T]

theorem Route.grid_fiber (U : Route D β) (T : ℕ) [NeZero T]
    (hv : primitive v) (hl : 0 < L) (hlv : L ≤ size v) (hk : 2*N/L/d ≤ K-2)
    (hs : supported N F Q D g h) :
    ∑ w ∈ fiber N D β v, pairValue F Q g h v w =
      ∑ c ∈ cells T K, original U F h c (signal Q D g β) v := by
  by_cases ha : compatible D β (red d v)
  · rw [U.grid_sum T hv hl hlv hk ha _ (fun w hD _ => hs v w hD)]
    refine sum_congr rfl fun c _ => ?_
    have he : red d (U.atCell c v) = β :=
      (column_lift_iff.mp (lift_translate (U.at_lift hv ha) _)).2
    simp only [pairValue,he,original,sliceWeight,signal,effective,ite_eq_left ha,ite_mul,zero_mul]
  have he : fiber N D β v = ∅ := by
    exact eq_empty_of_forall_notMem (fun _ hw => ha (necessary hw))
  simp [he,original,sliceWeight,signal,effective,ha]

theorem section_grid (T : ℕ) [NeZero T] (hv : primitive v) (hl : 0 < L)
    (hlv : L ≤ size v) (hk : 2*N/L/d ≤ K-2) (hs : supported N F Q D g h) :
    sectionValue N F Q D g h v =
      ∑ c ∈ cells T K, ∑ β,
        original (Route.choose D β) F h c (signal Q D g β) v := by
  rw [sectionValue,← sum_fiberwise _ (red d),sum_comm (s := cells T K)]
  refine sum_congr rfl fun β _ => ?_
  rw [filter_filter]
  exact (Route.choose D β).grid_fiber T hv hl hlv hk hs

theorem content_grid (T : ℕ) [NeZero T] (hl : 0 < L)
    (hv : separated L s) (hk : 2*N/L/d ≤ K-2) (hs : supported N F Q D g h) :
    ∑ v ∈ visible s, sectionValue N F Q D g h v =
      ∑ c ∈ cells T K, ∑ β, cellSum s F Q D g h c β := by
  rw [sum_congr rfl (fun v hx => section_grid T (mem_visible.mp hx).2 hl
    (hv v (mem_visible.mp hx).1) hk hs),sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem fixed_content [Fact p.Prime] (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (hk : 1 ≤ K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (hn : 4*R*S ≤ M)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ)
    (hp : 1 ≤ P) (hu : 1 ≤ E) (he : 2*T*W ≤ E*d*P)
    (hK : 2*N/L/d ≤ K-2) (hn' : supported N F Q D g h) :
    ‖∑ v ∈ visible s, sectionValue N F Q D g h v‖ ≤
      stepCost S δ K P E B (budget Q S A M (n+F.card) d) T d F.card := by
  rw [content_grid T hl hv hK hn']
  exact stage_sum hc hb hq hs hl hr hv hf hk hm hg ha hn hw hd hp hu he

end Columns

end Plane

end
end
end Complements
