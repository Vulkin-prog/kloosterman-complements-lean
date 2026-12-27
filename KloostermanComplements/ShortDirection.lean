module

public import KloostermanComplements.LineCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A primitive vector of sup norm at most the square root of the index -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

def size (x : Point) : ℝ := max |(x.1:ℝ)| |(x.2:ℝ)|

variable {x y : Point} {R : ℝ} {p : ℕ}

theorem size_nonneg (x : Point) : 0 ≤ size x := (abs_nonneg _).trans (le_max_left _ _)
theorem size_fst (x : Point) : |(x.1:ℝ)| ≤ size x := le_max_left _ _
theorem size_snd (x : Point) : |(x.2:ℝ)| ≤ size x := le_max_right _ _
theorem size_le : size x ≤ R ↔ x ∈ square R := max_le_iff.trans mem_square.symm
theorem self_square (x : Point) : x ∈ square (size x) := size_le.mp le_rfl

theorem size_pos (h : x ≠ 0) : 0 < size x := by
  by_contra! h'
  apply h
  have ha := (size_fst x).trans h'
  have hb := (size_snd x).trans h'
  simp at ha hb
  exact Prod.ext ha hb

theorem size_mul (x : Point) (g : ℤ) :
    size (g • x) = |(g:ℝ)| * size x := by
  simp [size, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg (g:ℝ))]

theorem red_inj_at_zero (h : size x < p) (he : red p x = 0) :
    x = 0 := by
  have H (a : ℤ) (ha : |(a:ℝ)| < p) (hb : (a:ZMod p) = 0) : a = 0 := by
    have hc : |a| < (p:ℤ) := by exact_mod_cast ha
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hb) (by
        apply (Nat.cast_lt (α := ℤ)).mp
        simpa [Int.natCast_natAbs] using hc)
  exact Prod.ext (H _ ((size_fst x).trans_lt h) (congrArg Prod.fst he))
    (H _ ((size_snd x).trans_lt h) (congrArg Prod.snd he))

theorem primitive_shorten [Fact p.Prime] (hx : red p x ≠ 0) :
    ∃ b : Point, primitive b ∧ size b ≤ size x ∧ line p b = line p x := by
  have hn : x ≠ 0 := by intro h; exact hx (by simp [h,red])
  obtain ⟨g,b,hg,hb,he⟩ := gcd_split hn
  subst x
  refine ⟨b,hb,?_,line_eq hx hb.red_ne ?_⟩
  · rw [size_mul]
    have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
    exact le_mul_of_one_le_left (size_nonneg b) (hg'.trans (le_abs_self _))
  · rw [red_zsmul, det_multiple, det_self, mul_zero]

/-- Two points in a square of side floor(√p) have the same determinant. -/
theorem short_difference (x : Point) (p : ℕ) [NeZero p] :
    ∃ b : Point, b ≠ 0 ∧ size b ≤ √p ∧ b ∈ line p x := by
  let n := ⌊√(p:ℝ)⌋₊+1
  let box := range n ×ˢ range n
  let pt (a : ℕ × ℕ) : Point := (a.1,a.2)
  let f (a : ℕ × ℕ) := det (red p x) (red p (pt a))
  have hi : p < n*n := by
    have h : √(p:ℝ) < n := by simpa [n] using Nat.lt_floor_add_one (√(p:ℝ))
    have ht := (Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h
    rw [sq] at ht
    exact_mod_cast ht
  have hc : (univ : Finset (ZMod p)).card < box.card := by
    simpa [box, ZMod.card] using hi
  obtain ⟨a,ha,b,hb,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := f)
    hc (fun _ _ => mem_univ _)
  have he' : pt a ≠ pt b := by
    intro he'
    apply hne
    simpa [pt,Prod.ext_iff] using he'
  have hy (i j : ℕ) (h₁ : i ∈ range n) (h₂ : j ∈ range n) :
      |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| ≤ √p := by
    simp only [mem_range,n] at h₁ h₂
    have h₃ : |(i:ℤ) - (j:ℤ)| ≤ (⌊√(p:ℝ)⌋₊:ℤ) := abs_le.mpr (by omega)
    exact (show |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| ≤ (⌊√(p:ℝ)⌋₊:ℝ) by exact_mod_cast h₃).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  refine ⟨pt a - pt b, sub_ne_zero.mpr he', max_le ?_ ?_, ?_⟩
  · exact hy _ _ (mem_product.mp ha).1 (mem_product.mp hb).1
  · exact hy _ _ (mem_product.mp ha).2 (mem_product.mp hb).2
  · change det (red p x) (red p (pt a - pt b)) = 0
    change det (red p x) (red p (pt a)) = det (red p x) (red p (pt b)) at he
    simp [det,red] at he ⊢
    linear_combination he

theorem line_vector [Fact p.Prime] (hx : red p x ≠ 0) :
    ∃ b : Point, primitive b ∧ size b ≤ √p ∧ line p b = line p x := by
  obtain ⟨z,hz,hb,hk⟩ := short_difference x p
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : √(p:ℝ) < p := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hr : red p z ≠ 0 := fun h => hz (red_inj_at_zero (hb.trans_lt ht) h)
  obtain ⟨b,h₁,h₂,h₃⟩ := primitive_shorten hr
  exact ⟨b,h₁,h₂.trans hb,h₃.trans (line_eq hx hr hk)⟩

end Plane

end
end
end Complements
