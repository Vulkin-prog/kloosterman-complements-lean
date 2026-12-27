module

public import KloostermanComplements.CompatibleAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The main term of a grid cell after summing the compatible residues -/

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

variable {S L R Y B A K H W δ : ℝ} {M n d T h p : ℕ} {D : ℤ} {s : Finset Point}
  {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p} {β : Residue d}
  {c : Cell T} [NeZero d] [NeZero T]

def cellMain (s : Finset Point) (F : Finset Face) (Q : Quad p)
    (D : ℤ) (g : Residue d → Residue d → ℂ) (h : ℕ) (c : Cell T) (β : Residue d) :=
  (∑ v ∈ visible (slice s F h d c), signal Q D g β v) / (T:ℂ)

omit [NeZero T] in
theorem sum_main (s : Finset Point) (F : Finset Face) (Q : Quad p)
    (D : ℤ) (g : Residue d → Residue d → ℂ) (h : ℕ) (c : Cell T) :
    ∑ β, cellMain s F Q D g h c β = (d:ℂ) *
    (∑ v ∈ visible (slice s F h d c), average D g (red d v) * Q.weight v) / (T:ℂ) := by
  simp only [cellMain,← sum_div]
  rw [sum_comm,mul_sum]
  exact congrArg (· / (T:ℂ)) (sum_congr rfl fun v hv => signal_sum Q D g (mem_visible.mp hv).2)

theorem main_bound [Fact p.Prime] (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hc : 4*R*S ≤ M) (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (ht : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (D : ℤ) :
    ‖∑ β, cellMain s F Q D g h c β‖ ≤ d*budget Q S A M (n+F.card) d / T := by
  have he := hr.slice_region hf ht hm
  have hh := hv.subset (slice_subset F h d c)
  rw [sum_main,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Q.constant hq hs hc he (hh.nonzero hl) (hg.average_le D) ha) (by positivity)) (by positivity)

def cellSum (s : Finset Point) (F : Finset Face) (Q : Quad p)
    (D : ℤ) (g : Residue d → Residue d → ℂ) (h : ℕ) (c : Cell T) (β : Residue d) :=
  ∑ v ∈ visible s, original (Route.choose D β) F h c (signal Q D g β) v

def faceCost (s : Finset Point) (W B : ℝ) (h d : ℕ) (c : Cell T) (f : Face) :=
  ((band s W h d c f).card:ℝ)/T + B

theorem single_error (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (ht : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ) (β : Residue d) :
    ‖cellSum s F Q D g h c β - cellMain s F Q D g h c β‖ ≤
      remote S δ T + (∑ f ∈ F, faceCost s W B h d c f) + B := by
  let U := Route.choose D β
  let G := signal Q D g β
  let a := ∑ v ∈ visible s, approximate U F h c G v
  refine (norm_sub_le_norm_sub_add_norm_sub _ a _).trans (add_le_add ?_ ?_)
  · refine (error_sum hl hs hr.inside hv hf hw hd (hg.signal_le Q D β) U h c).trans ?_
    exact add_le_add le_rfl (sum_le_sum fun f _ => hc.boundary hb hq
      (band_filled hr.filled) ((band_subset _ _ _ _ _).trans hr.inside)
      (hv.subset (band_subset _ _ _ _ _)) U c.2)
  · have hh := hr.slice_region hf ht hm
    have Hm := hc β U (effective D g β) Q.nums Q.weights _ (hg.effective_le D β)
      hq.nonzero hq.numerators Q.small hh.filled hh.inside (hv.subset (slice_subset F h d c))
    unfold a
    rw [approximate_sum]
    exact Hm.error hb c.2

theorem combined_cell [Fact p.Prime] (hc : controls S L R B T d D) (hb : 0 ≤ B)
    (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hr : Region S M n s) (hv : separated L s)
    (hf : ∀ f ∈ F, Face.low H f) (ht : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) (hg : unit g) (ha : 0 < A) (hn : 4*R*S ≤ M)
    (hw : width H L δ S D d ≤ W) (hd : 0 < δ) :
    ‖∑ β, cellSum s F Q D g h c β‖ ≤
      d*budget Q S A M (n+F.card) d / T +
      (d:ℝ)^2 * (remote S δ T + (∑ f ∈ F, faceCost s W B h d c f) + B) := by
  refine (norm_le_norm_sub_add _ (∑ β, cellMain s F Q D g h c β)).trans ?_
  rw [← sum_sub_distrib,add_comm]
  refine add_le_add (main_bound hq hs hl hn hr hv hf ht hm hg ha D) ?_
  refine (norm_sum_le _ _).trans ?_
  have hi := sum_le_sum (s := univ) (fun β _ =>
    single_error hc hb hq hs hl hr hv hf ht hm hg hw hd β)
  simpa only [sum_const,nsmul_eq_mul,card_univ,Residue,Fintype.card_prod,ZMod.card,
    Nat.cast_mul,sq] using hi

end Columns

end Plane

end
end
end Complements
