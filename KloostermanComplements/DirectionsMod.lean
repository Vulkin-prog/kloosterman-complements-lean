module

public import KloostermanComplements.WeightedKernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive vectors and projective directions over a prime field -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

def primitive (x : Point) := IsCoprime x.1 x.2

def line (p : ℕ) (x : Point) : Set Point :=
  {z | det (red p x) (red p z) = 0}

theorem det_self {K : Type*} [CommRing K] (x : K × K) : det x x = 0 := by
  simp [det,mul_comm]

theorem det_swap {K : Type*} [CommRing K] (x y : K × K) : det x y = -det y x := by
  simp [det]
  ring

theorem det_multiple {K : Type*} [CommRing K] (x y : K × K) (a : K) :
    det (a • x) y = a * det x y := by
  simp [det]
  ring

theorem proportional {K : Type*} [Field K] {x y : K × K} (hx : x ≠ 0) (h : det x y = 0) :
    ∃ c : K, y = c • x := by
  have H := sub_eq_zero.mp h
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
    have h₃ : y.1 = 0 := (mul_eq_zero.mp (H.symm.trans (by rw [h₁, zero_mul]))).resolve_left h₂
    exact ⟨y.2/x.2, Prod.ext (by simp [h₁,h₃]) (div_mul_cancel₀ _ h₂).symm⟩
  · refine ⟨y.1/x.1, Prod.ext (div_mul_cancel₀ _ h₁).symm ?_⟩
    change y.2 = y.1/x.1*x.2
    field_simp
    linear_combination H

variable {p : ℕ} {x y : Point}

theorem primitive.red_ne (hx : primitive x) [Nontrivial (ZMod p)] :
    red p x ≠ 0 := by
  intro he
  obtain ⟨a,b,h⟩ := hx
  have hh : (a:ZMod p) * (red p x).1 + (b:ZMod p) * (red p x).2 = 1 := by
    simpa [red] using congrArg (Int.cast : ℤ → ZMod p) h
  simp [he] at hh

theorem self_line (p : ℕ) (x : Point) : x ∈ line p x := det_self _

theorem line_eq [Fact p.Prime] (hx : red p x ≠ 0) (hy : red p y ≠ 0)
    (h : det (red p x) (red p y) = 0) : line p y = line p x := by
  obtain ⟨c,hc⟩ := proportional hx h
  have hn : c ≠ 0 := by rintro rfl; exact hy (hc.trans (zero_smul _ _))
  ext w
  simp only [line,Set.mem_ofPred_eq,hc,det_multiple,mul_eq_zero,hn,false_or]

theorem in_line [Fact p.Prime] (hx : red p x ≠ 0) (hy : red p y ≠ 0) :
    y ∈ line p x ↔ line p y = line p x :=
  ⟨line_eq hx hy, fun h => h ▸ self_line p y⟩

theorem primitive.nonzero (hx : primitive x) : x ≠ 0 := by
  intro he
  obtain ⟨a,b,h⟩ := hx
  simp [he] at h

theorem gcd_split (hx : x ≠ 0) :
    ∃ (g : ℤ) (y : Point), 1 ≤ g ∧ primitive y ∧ x = g • y := by
  let g : ℤ := x.1.gcd x.2
  obtain ⟨a,ha⟩ : g ∣ x.1 := Int.gcd_dvd_left _ _
  obtain ⟨b,hb⟩ : g ∣ x.2 := Int.gcd_dvd_right _ _
  have hn : g ≠ 0 := by
    intro he
    exact hx (Prod.ext (by simpa [he] using ha) (by simpa [he] using hb))
  have hg : 1 ≤ g := by have : 0 ≤ g := Nat.cast_nonneg _; omega
  refine ⟨g,(a,b),hg,⟨x.1.gcdA x.2, x.1.gcdB x.2, ?_⟩, Prod.ext ha hb⟩
  apply mul_left_cancel₀ hn
  change g * (x.1.gcdA x.2 * a + x.1.gcdB x.2 * b) = g * 1
  calc
    _ = (g*a)*x.1.gcdA x.2 + (g*b)*x.1.gcdB x.2 := by ring
    _ = _ := by rw [← ha, ← hb, ← Int.gcd_eq_gcd_ab, mul_one]

end Plane

end
end
end Complements
