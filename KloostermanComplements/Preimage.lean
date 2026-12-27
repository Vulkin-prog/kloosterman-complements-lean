module

public import KloostermanComplements.GroupLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preimages of convex lattice domains -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p : ℕ}

namespace Frame
variable (B : Frame p)

variable {s : Finset Point} {S L J : ℝ} {x : Point}

/-- Input box truncated by the original domain. -/
def domain (L : ℝ) (s : Finset Point) : Finset Point :=
  (square L).filter fun h => B.apply h ∈ s

@[simp] theorem mem_domain :
    x ∈ B.domain L s ↔ x ∈ square L ∧ B.apply x ∈ s := mem_filter

theorem domain_sub (L : ℝ) (s : Finset Point) :
    B.domain L s ⊆ square L := filter_subset _ _

theorem domain_filled (hs : Filled s) (L : ℝ) : Filled (B.domain L s) := by
  intro x hx y hy a b ha hb he z hz
  obtain ⟨hl,hx⟩ := (B.mem_domain (L := L)).mp hx
  obtain ⟨hr,hy⟩ := (B.mem_domain (L := L)).mp hy
  refine (B.mem_domain).mpr ⟨square_filled L hl hr a b ha hb he z hz,hs hx hy a b ha hb he _ ?_⟩
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  ext <;> simp [realPt,apply,act,dot] at h₁ h₂ ⊢ <;> rw [h₁,h₂] <;> ring

def inputs (L : ℝ) (s : Finset Point) :=
  (B.domain L s).filter fun h => primitive (B.apply h)

theorem mem_inputs :
    x ∈ B.inputs L s ↔ x ∈ square L ∧ B.apply x ∈ s ∧ primitive (B.apply x) := by
  rw [inputs,mem_filter,B.mem_domain,and_assoc]

theorem points_as_inputs [Fact p.Prime] (hs : s ⊆ square S)
    (hf : B.Fits (2*J*√p)) (hl : 2*(2*J*√p)*S/p ≤ L) :
    B.points s = (B.inputs L s).image B.apply := by
  ext v
  rw [mem_points, mem_image]
  constructor
  · rintro ⟨⟨hv,hp⟩,hk⟩
    obtain ⟨x,rfl⟩ := B.lift_mem hk
    have H := (hf.preimage (size_le.mpr (hs hv))).trans hl
    exact ⟨x, B.mem_inputs.mpr ⟨size_le.mp H,hv,hp⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(B.mem_inputs.mp hx).2,B.image_mem x⟩

theorem pull_sum [Fact p.Prime] (hs : s ⊆ square S)
    (hf : B.Fits (2*J*√p)) (hl : 2*(2*J*√p)*S/p ≤ L) (g : Point → ℂ) :
    ∑ v ∈ B.points s, g v = ∑ x ∈ B.inputs L s, g (B.apply x) := by
  rw [B.points_as_inputs hs hf hl,sum_image B.inj.injOn]

theorem count_inputs [Fact p.Prime] (hs : s ⊆ square S)
    (hf : B.Fits (2*J*√p)) (hl : 2*(2*J*√p)*S/p ≤ L) (hS : (p:ℝ) ≤ S) :
    ((B.inputs L s).card:ℝ) ≤ 36*S^2/p := by
  have he := B.point_count hS hs
  rwa [B.points_as_inputs hs hf hl,card_image_iff.mpr B.inj.injOn] at he

end Frame

end Plane

end
end
end Complements
