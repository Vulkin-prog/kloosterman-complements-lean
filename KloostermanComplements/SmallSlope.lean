module

public import KloostermanComplements.Gaps
public import KloostermanComplements.ContentSum
public import KloostermanComplements.Families
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting small primitive directions without a divisor loss -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane Plane.Columns Amplification

variable {ι : Type*} {s : Finset ι} {R H : ℝ} {a : Point}

def redPair (a : Point) : Point :=
  Classical.choose (divides_split (x := a) (dvd_refl _))

theorem red_mul (a : Point) : (content a:ℤ) • redPair a = a :=
  Classical.choose_spec (divides_split (x := a) (dvd_refl _))

theorem red_primitive (ha : a ≠ 0) : primitive (redPair a) := by
  apply primitive_iff_content.mpr
  have hc := Columns.content_pos ha
  apply Nat.eq_of_mul_eq_mul_left hc
  rw [← content_multiple,red_mul,mul_one]

theorem red_size (a : Point) : (content a:ℝ)*size (redPair a) = size a := by
  rw [← size_multiple,red_mul]

theorem red_one (ha : a ≠ 0) : 1 ≤ size (redPair a) :=
  size_one (red_primitive ha).nonzero

theorem red_le (ha : a ≠ 0) : size (redPair a) ≤ size a := by
  have hc : (1:ℝ) ≤ content a := by exact_mod_cast Columns.content_pos ha
  exact (le_mul_of_one_le_left (zero_le_one.trans (red_one ha)) hc).trans_eq (red_size a)

theorem side_count (hr : 1 ≤ R) (u v g : ι → ℤ)
    (h : ∀ i ∈ s, 1 ≤ |(u i:ℝ)| ∧ |(u i:ℝ)| ≤ H ∧ |(u i:ℝ)| ≤ R ∧
       |(v i:ℝ)| ≤ |(u i:ℝ)| ∧ |(g i:ℝ)| * |(u i:ℝ)| ≤ R)
    (he : ∀ i ∈ s, ∀ j ∈ s, u i = u j → v i = v j → g i = g j → i = j)
    (hh : 0 ≤ H) : (s.card:ℝ) ≤ 27*H*R := by
  have hr' := zero_lt_one.trans_le hr
  rcases s.eq_empty_or_nonempty with h₀|⟨b,hb⟩
  · rw [h₀,card_empty,Nat.cast_zero];positivity
  have hH := (h b hb).1.trans (h b hb).2.1
  have hu := ways u (Plane.axis_size hH) (s := s)
    (fun i hi => Plane.mem_axis.mpr (h i hi).2.1)
  have hp (i : ι) (hi : i ∈ s) := And.intro hi (h i hi)
  refine (price hp hu (V := 9*R) (by positivity) ?_).trans_eq (by ring)
  intro k hk t ht
  have hK := hk.2.1
  have hk' := zero_lt_one.trans_le hK
  have hfr : 1 ≤ R/|(u k:ℝ)| := (one_le_div hk').mpr hk.2.2.2.1
  have hv := ways v (Plane.axis_size hK) (s := t)
    (fun i hi => Plane.mem_axis.mpr ((ht i hi).2 ▸ (ht i hi).1.2.2.2.2.1))
  have hg := ways g (Plane.axis_size hfr) (s := t)
    (fun i hi => Plane.mem_axis.mpr ((le_div_iff₀ hk').mpr (by
      rw [← (ht i hi).2];exact (ht i hi).1.2.2.2.2.2)))
  refine ((hv.pair hg).finish ?_).trans_eq (by field_simp;ring)
  intro i hi j hj hj'
  exact he i (ht i hi).1.1 j (ht j hj).1.1 ((ht i hi).2.trans (ht j hj).2.symm)
    (Prod.mk.inj hj').1 (Prod.mk.inj hj').2

theorem slope_count (hr : 1 ≤ R) (hh : 0 ≤ H) (f : ι → Point)
    (hi : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j)
    (h : ∀ i ∈ s, f i ≠ 0 ∧ size (f i) ≤ R ∧ size (redPair (f i)) ≤ H) :
    (s.card:ℝ) ≤ 54*H*R := by
  let u (i : ι) := (redPair (f i)).1
  let v (i : ι) := (redPair (f i)).2
  let g (i : ι) : ℤ := content (f i)
  have he (i : ι) (hi' : i ∈ s) (j : ι) (hj : j ∈ s)
      (hu : u i = u j) (hv : v i = v j) (hg : g i = g j) : i = j := by
    refine hi i hi' j hj ?_
    have hl : redPair (f i) = redPair (f j) := Prod.ext hu hv
    exact (red_mul _).symm.trans ((congrArg₂ (fun m : ℤ => fun a : Point => m • a)
      hg hl).trans (red_mul _))
  have hs (i : ι) (hi' : i ∈ s) :
      1 ≤ max |(u i:ℝ)| |(v i:ℝ)| ∧ max |(u i:ℝ)| |(v i:ℝ)| ≤ H ∧
      max |(u i:ℝ)| |(v i:ℝ)| ≤ R ∧
      |(g i:ℝ)| * max |(u i:ℝ)| |(v i:ℝ)| ≤ R := by
    obtain ⟨hp,hq,hw⟩ := h i hi'
    refine ⟨red_one hp,hw,(red_le hp).trans hq,?_⟩
    unfold g
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact (red_size _).trans_le hq
  let P (i : ι) := |(v i:ℝ)| ≤ |(u i:ℝ)|
  refine (FreeNumerator.count_or P (side_count hr u v g ?_ ?_ hh)
    (side_count hr v u g ?_ ?_ hh)).trans_eq (by ring)
  · intro i hi'
    obtain ⟨hi',hl⟩ := mem_filter.mp hi'
    have hw := hs i hi'
    rw [max_eq_left hl] at hw
    exact ⟨hw.1,hw.2.1,hw.2.2.1,hl,hw.2.2.2⟩
  · exact fun i h₁ j h₂ => he i (mem_filter.mp h₁).1 j (mem_filter.mp h₂).1
  · intro i hi'
    obtain ⟨hi',hl⟩ := mem_filter.mp hi'
    have hw := hs i hi'
    have ht := (lt_of_not_ge hl).le
    rw [max_eq_right ht] at hw
    exact ⟨hw.1,hw.2.1,hw.2.2.1,ht,hw.2.2.2⟩
  · exact fun i h₁ j h₂ hv hu => he i (mem_filter.mp h₁).1 j (mem_filter.mp h₂).1 hu hv

end Shifts

end
end
end Complements
