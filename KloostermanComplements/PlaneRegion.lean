module

public import KloostermanComplements.FilterCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer half-spaces preserving convexity and uniform character tests -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {S L M B : ℝ} {m n : ℕ} {u : Point} {s : Finset Point}

def below (s : Finset Point) (u : Point) (t : ℤ) :=
  s.filter fun x => dot u x < t

theorem clip_filled (hs : Filled s) (u : Point) (t : ℤ) : Filled (below s u t) := by
  intro x hx y hy a b ha hb he z hz
  obtain ⟨hl,hh⟩ := mem_filter.mp hx
  obtain ⟨hr,hk⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hs hl hr a b ha hb he z hz,?_⟩
  have H : ((dot u z:ℤ):ℝ) = a*(dot u x:ℤ)+b*(dot u y:ℤ) := by
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    simp [realPt,dot] at h₁ h₂ ⊢
    rw [h₁,h₂]; ring
  have h₁ : ((dot u x:ℤ):ℝ) < t := by exact_mod_cast hh
  have h₂ : ((dot u y:ℤ):ℝ) < t := by exact_mod_cast hk
  apply Int.cast_lt (R := ℝ) |>.mp
  rw [H]
  have hmax := max_lt h₁ h₂
  exact lt_of_le_of_lt (by
    simpa only [← add_mul,he,one_mul] using
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ((dot u x:ℤ):ℝ) ((dot u y:ℤ):ℝ)) ha)
        (mul_le_mul_of_nonneg_left (le_max_right ((dot u x:ℤ):ℝ) ((dot u y:ℤ):ℝ)) hb)) hmax

def overhead (M : ℕ) := Sampling.Arc.fee (2*M+1)

theorem one_le_overhead (M : ℕ) : 1 ≤ overhead M := by
  have h : (1:ℝ) ≤ ((2*M+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  unfold overhead Sampling.Arc.fee
  linarith [Real.log_nonneg h]

/-- Every extra integer cut costs at most one factor overhead M, provided
the form is bounded by M on the original square. -/
structure Region (S : ℝ) (M n : ℕ) (s : Finset Point) : Prop where
  inside : s ⊆ square S
  filled : Filled s
  price : ∀ {F : Point → ℂ} {B : ℝ}, Tests (square S) F B → Tests s F ((overhead M)^n * B)

namespace Region
variable {N : ℕ}

theorem box (S : ℝ) (N : ℕ) : Region S N 0 (square S) :=
  ⟨Subset.rfl,square_filled _,fun h => by simpa using h⟩

theorem extend (h : Region S N m s) (hle : m ≤ n) : Region S N n s := by
  refine ⟨h.inside,h.filled,fun hh => (h.price hh).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_overhead _) hle) hh.nonneg

theorem cut (h : Region S N n s) (hu : ∀ x ∈ s, |dot u x| ≤ (N:ℤ)) (t : ℤ) :
    Region S N (n+1) (below s u t) := by
  refine ⟨fun _ hx => h.inside (mem_filter.mp hx).1,clip_filled h.filled _ _,?_⟩
  intro F B hf
  rw [pow_succ',mul_assoc]
  exact (h.price hf).narrow hu t

theorem by_size (h : Region S N n s) (hu : size u ≤ M) (hb : 2*M*S ≤ N) (t : ℤ) :
    Region S N (n+1) (below s u t) := by
  refine h.cut (fun x hx => ?_) t
  exact_mod_cast (dot_bound hu (size_le.mpr (h.inside hx))).trans hb

end Region

end Columns

end Plane

end
end
end Complements
