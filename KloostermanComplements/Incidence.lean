module

public import KloostermanComplements.CommonRows
public import KloostermanComplements.LinearReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extracting two differences shared by many of the original rows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

def cross (a : ℤ) (α : ℝ) (x y : ℤ) (ζ ξ : ℝ) :=
  ((x:ℝ)-a)*(ζ-α)+((y:ℝ)-a)*(ξ-α)

structure Geometry (M Z : ℝ) : Prop where
  big : 10^100 ≤ Z
  large : Z^48 ≤ M

structure Graph (M Z : ℝ) (a : ℤ) (α b : ℝ) (f g : ℤ → ℝ)
    (s : Finset ℤ) (A : ℤ → Finset ℤ) : Prop extends Geometry M Z where
  centre : a ∈ dyad M
  rows : s ⊆ dyad M
  cols : ∀ i ∈ s, A i ⊆ dyad M
  window : ∀ i ∈ s, Near (i*f i-b) (Z/M)
  edges : ∀ y ∈ s, ∀ x ∈ A y, Near (cross a α x y (f y) (g x)) (Z/M)
  many : M^2/Z ≤ ∑ y ∈ s, ((A y).card:ℝ)

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}

namespace Geometry
variable (h : Geometry M Z)
include h

theorem zone : 1 ≤ Z := le_trans (by norm_num) h.big
theorem zp : 0 < Z := zero_lt_one.trans_le h.zone
theorem mone : 1 ≤ M := (one_le_pow₀ h.zone).trans h.large
theorem mp : 0 < M := zero_lt_one.trans_le h.mone

theorem pow_le {k : ℕ} (hk : k ≤ 48) : Z^k ≤ M :=
  (pow_le_pow_right₀ h.zone hk).trans h.large

theorem top {k : ℕ} (hk : k+1 ≤ 48) {C : ℝ} (hc : C ≤ 10^100) : C*Z^k ≤ M :=
  (mul_le_mul_of_nonneg_right (hc.trans h.big) (pow_nonneg h.zp.le k)).trans
    (by rw [← pow_succ'];exact h.pow_le hk)

theorem gap : 100*(4*Z) ≤ M/Z^8 := by
  rw [le_div_iff₀ (pow_pos h.zp 8)]
  exact le_trans (le_of_eq (by ring)) (h.top (k := 9) (by decide) (C := 400) (by norm_num))

end Geometry

namespace Graph
variable (h : Graph M Z a α b f g s A)
include h

theorem dense : ∃ t : Finset ℤ, M/(4*Z) ≤ t.card ∧
    ∀ y ∈ t, y ∈ s ∧ M/(4*Z) ≤ (A y).card := by
  have hm := h.mp
  have hz := h.zp
  have hh : (s.card:ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr (card_le_card h.rows)).trans (dyad_bound h.mone)
  have he (i : ℤ) (hi : i ∈ s) : ((A i).card:ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr (card_le_card (h.cols i hi))).trans (dyad_bound h.mone)
  refine ⟨popular s (fun i => ((A i).card:ℝ)) (M/(4*Z)),
    popular_lower (by positivity) (by positivity) hh he ?_,fun _ hi => mem_filter.mp hi⟩
  exact le_trans (le_of_eq (by field_simp;ring)) h.many

theorem difference {x x' y : ℤ} (hy : y ∈ s) (hx : x ∈ A y) (hx' : x' ∈ A y) :
    Near (((x-x':ℤ):ℝ)*(f y-α)+((y:ℝ)-a)*(g x-g x')) (2*Z/M) := by
  exact ((h.edges _ hy _ hx).sub (h.edges _ hy _ hx')).change
    (by unfold cross;push_cast;ring) (le_of_eq (by ring))

end Graph

end Rows

end
end
end Complements
