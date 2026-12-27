module

public import KloostermanComplements.LinkBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting by a sequence of coordinates with uniform fibre bounds -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι κ μ : Type*} [DecidableEq κ] [DecidableEq μ]
  {s : Finset ι} {f : ι → κ} {g : ι → μ} {U V : ℝ}

def Ways (s : Finset ι) (f : ι → κ) (U : ℝ) : Prop :=
  ((s.image f).card:ℝ) ≤ U

theorem ways (f : ι → κ) {t : Finset κ} (ht : (t.card:ℝ) ≤ U)
    (h : ∀ i ∈ s, f i ∈ t) : Ways s f U :=
  (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr h))).trans ht

theorem Ways.pair (hf : Ways s f U) (hg : Ways s g V) :
    Ways s (fun i => (f i,g i)) (U*V) := by
  refine FreeNumerator.count_pair (s := s.image f) (t := s.image g) ?_ hf hg
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨mem_image_of_mem _ hj,mem_image_of_mem _ hj⟩

theorem Ways.finish (hf : Ways s f U) (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) :
    (s.card:ℝ) ≤ U :=
  FreeNumerator.count_inj f (fun _ hi => mem_image_of_mem _ hi) h hf

theorem Ways.mono (hf : Ways s f U) (h : U ≤ V) : Ways s f V := LE.le.trans hf h

theorem price {P : ι → Prop} (hp : ∀ i ∈ s, P i) (hf : Ways s f U) (hv : 0 ≤ V)
    (h : ∀ a, P a → ∀ t : Finset ι, (∀ i ∈ t, P i ∧ f i = f a) → (t.card:ℝ) ≤ V) :
    (s.card:ℝ) ≤ U * V := by
  refine FreeNumerator.count_fibers_le f (fun _ hi => mem_image_of_mem _ hi) hf hv ?_
  intro k hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
  exact h a (hp a ha) _ fun i hi =>
    ⟨hp i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

theorem ways_box {w : Setting} {M : ℝ} (f : ι → ℤ) (hb : balanced w.Y w.x M)
    (h : ∀ i ∈ s, f i ∈ dyad M) : Ways s f w.upper :=
  ways f (w.box_card hb) h

theorem ways_pool {w : Setting} (f : ι → ℤ) (h : ∀ i ∈ s, f i ∈ w.pool) :
    Ways s f (w.x*w.L) := ways f w.pool_size h

theorem ways_dvd (w : Setting) (f : ι → ℤ) {z : ℤ} (hz : z ≠ 0) (hu : |(z:ℝ)| ≤ w.Y^256)
    (h : ∀ i ∈ s, f i ∣ z) : Ways s f (w.x^2) :=
  ways f (w.tau hu) fun i hi => (FreeNumerator.mem_signs hz).mpr (h i hi)

end Amplification

end
end
end Complements
