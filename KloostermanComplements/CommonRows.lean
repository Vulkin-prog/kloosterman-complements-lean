module

public import KloostermanComplements.ClosePairs
public import KloostermanComplements.Popularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A gap at any prescribed scale shared by a positive fraction of the rows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {ι κ : Type*} [DecidableEq κ]

theorem sum_supports (s : Finset ι) (t : Finset κ) (f : ι → Finset κ) (h : ∀ i ∈ s, f i ⊆ t) :
    (∑ j ∈ t, ((s.filter fun i => j ∈ f i).card:ℝ)) = ∑ i ∈ s, ((f i).card:ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_boole,show t.filter (fun j => j ∈ f i) = f i by
    ext x;exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨h i hi hx,hx⟩⟩]

variable {M D L : ℝ} {a b : ℤ} {s : Finset ℤ}

def candidates (M L D : ℝ) :=
  ((dyad M) ×ˢ (dyad M)).filter fun z =>
    L/(100*D) ≤ |(z.1:ℝ)-z.2| ∧ |(z.1:ℝ)-z.2| ≤ L

theorem tight_mem {u : Finset ℤ} (h : u ⊆ dyad M) (hl : 0 < L) :
    tight u L D ⊆ candidates M L D := by
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hi,hj,hg⟩ := mem_matching.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h hi,h hj⟩,he,bucket_close hl hg⟩

theorem candidate_count (hm : 1 ≤ M) (hl : 1 ≤ L) :
    ((candidates M L D).card:ℝ) ≤ 6*M*L := by
  refine (FreeNumerator.card_le_image_pair Prod.fst (fun z => z.1-z.2)
    ?_ ?_ ?_ (dyad_bound hm) (Plane.axis_size hl)).trans_eq (by ring)
  · exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).1
  · intro z hz
    rw [Plane.mem_axis,Int.cast_sub]
    exact (mem_filter.mp hz).2.2
  · intro i _ j _ he hf
    exact Prod.ext he (by omega)

theorem common_rows (A : ℤ → Finset ℤ) (hs : s.Nonempty)
    (h : ∀ y ∈ s, A y ⊆ dyad M ∧ M/D ≤ (A y).card)
    (hd : 1 ≤ D) (hl : 100*D ≤ L) (hu : L ≤ M) :
    ∃ a b : ℤ, L/(100*D) ≤ |(a:ℝ)-b| ∧ |(a:ℝ)-b| ≤ L ∧
      ∃ t : Finset ℤ, (s.card:ℝ)/(72*D^2) ≤ t.card ∧
        ∀ y ∈ t, y ∈ s ∧ a ∈ A y ∧ b ∈ A y := by
  have hp : 0 < D := by linarith
  have hl' : 0 < L := by linarith
  have hm : 0 < M := by linarith
  have hi (y : ℤ) (hy : y ∈ s) := tight_lower (h y hy).1 hp (h y hy).2 hl hu
  let f (y : ℤ) := tight (A y) L D
  have ht := sum_supports s (candidates M L D) f (fun y hy => tight_mem (h y hy).1 hl')
  have hn : (candidates M L D).Nonempty := by
    obtain ⟨y,hy⟩ := hs
    have hh := (show 0 < M*L/(12*D^2) by positivity).trans_le (hi y hy)
    exact (card_pos.mp (by exact_mod_cast hh :
      0 < (tight (A y) L D).card)).mono (tight_mem (h y hy).1 hl')
  have hb : 6*M*L*((s.card:ℝ)/(72*D^2)) ≤
      ∑ j ∈ candidates M L D, ((s.filter fun i => j ∈ f i).card:ℝ) := by
    rw [ht]
    calc
      _ = ∑ _y ∈ s, M*L/(12*D^2) := by rw [sum_const,nsmul_eq_mul];ring
      _ ≤ _ := sum_le_sum hi
  obtain ⟨⟨a,b⟩,ha,hc⟩ := some_average (by positivity)
    (candidate_count (by linarith) (by linarith)) hn hb
  obtain ⟨_,hg,hg'⟩ := mem_filter.mp ha
  refine ⟨a,b,hg,hg',_,hc,?_⟩
  intro y hy
  obtain ⟨hy,hf⟩ := mem_filter.mp hy
  obtain ⟨h1,h2,_⟩ := mem_matching.mp (mem_filter.mp hf).1
  exact ⟨hy,h1,h2⟩

end Rows

end
end
end Complements
