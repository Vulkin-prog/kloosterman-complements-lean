module

public import KloostermanComplements.BoxDyads

/-! # The short side dichotomy and the complementary scale -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

variable {P T Z : Side} {M : ℝ}

/-- The two adjacent dyads of the product of the other sides. -/
def Adjacent (T Z : Side) (M : ℝ) : Prop :=
  M = T.scale * Z.scale ∨ M = 2 * (T.scale * Z.scale)

lemma Box.group (hb : Box x P T Z) (hm : Adjacent T Z M) :
    1 ≤ M ∧ x / 8 ≤ M * P.scale ∧ M * P.scale ≤ 4*x := by
  obtain ⟨hl,hu⟩ := hb.rotate.range
  have ht := hb.mid.one
  have hz := hb.right.one
  have hp := hb.left.pos
  have htz : 1 ≤ T.scale * Z.scale := one_le_mul_of_one_le_of_one_le ht hz
  have hn := mul_nonneg (zero_le_one.trans htz) hp.le
  rcases hm with rfl | rfl
  · exact ⟨htz,hl,by linarith only [hu,hn]⟩
  · exact ⟨by linarith only [htz],by linarith only [hl,hn],by linarith only [hu]⟩

lemma Box.group_bound (hb : Box x P T Z) (hm : Adjacent T Z M) (hx : 16 ≤ x)
    (hlarge : x ^ ((33:ℝ)/200) ≤ P.scale) : M ≤ 4 * x ^ ((167:ℝ)/200) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨h,_,hu⟩ := hb.group hm
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx0 ((33:ℝ)/200))
  refine (mul_le_mul_of_nonneg_left hlarge (zero_le_one.trans h)).trans (hu.trans_eq ?_)
  rw [mul_assoc,← Real.rpow_add hx0,show ((167:ℝ)/200 + 33/200) = 1 by norm_num,Real.rpow_one]

lemma Box.many (hb : Box x P T Z) (hx : 16 ≤ x)
    (hsmall : P.scale ≤ x ^ ((33:ℝ)/200)) : T.Live x ∨ Z.Live x := by
  rcases hb.mid.shape with rfl | ht
  · rcases hb.right.shape with rfl | hz
    · have h₁ := (hb.inside _ hb.left.last _ hb.mid.last _ hb.right.last).1
      simp only [pad,mul_one] at h₁
      have h₂ : x ^ ((33:ℝ)/200) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h₃ : 2 * Real.sqrt x ≤ x := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]
      linarith only [h₁,h₂,h₃,(hb.left.mem hb.left.last).2,hsmall]
    · exact .inr hz
  · exact .inl ht

lemma small_iff_prime (hx : 256 ≤ x) (hz : z0Param x ≤ bpZ x) (hl : P.Live x)
    (hs : P.scale ≤ x ^ ((33:ℝ)/200)) (hi : i ∈ P.set) :
    IsRoughGt (bpZ x) i ↔ i.Prime ∧ z0Param x < (i : ℝ) := by
  have hb := hl.sift.trans_lt (hl.low hi)
  have he := hz.trans_lt hb
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ bpZ x := Real.one_le_rpow (by linarith) (by norm_num)
  have hu : (i:ℝ) ≤ 2 * P.scale := (Nat.cast_le.mpr ((mem_Ioc.mp hi).2.trans hl.upper)).trans
    (Nat.floor_le (mul_nonneg zero_le_two ((zero_le_one.trans h1).trans hl.sift)))
  constructor
  · intro hr
    refine ⟨?_,he⟩
    by_contra hp
    have hi' : 1 < i := by exact_mod_cast h1.trans_lt hb
    have hmp := Nat.minFac_prime (ne_of_gt hi')
    have hdiv := Nat.minFac_dvd i
    have hm := hr i.minFac hmp hdiv
    have hsq := Nat.minFac_sq_le_self (zero_lt_one.trans hi') hp
    have hm2 : bpZ x ^ 2 < (i:ℝ) := by
      exact (pow_lt_pow_left₀ hm (zero_le_one.trans h1) (by decide : 2 ≠ 0)).trans_le
        (by exact_mod_cast hsq)
    have h4 : 2 ≤ x ^ ((31:ℝ)/200) := by
      have hh : (2:ℝ) ≤ x ^ ((1:ℝ)/8) := by
        rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0:ℝ) < 8),
            ← Real.rpow_mul hx0.le]
        norm_num
        linarith
      exact hh.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h5 : 2 * P.scale ≤ bpZ x ^ 2 := calc
      _ ≤ x ^ ((31:ℝ)/200) * x ^ ((33:ℝ)/200) := by
        have hp' := (zero_le_one.trans h1).trans hl.sift
        gcongr
      _ = _ := by
        rw [bpZ,← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0]
        norm_num
    exact hm2.not_ge (hu.trans h5)
  · rintro ⟨hp,_⟩ p hp' hpi
    rw [((Nat.prime_dvd_prime_iff_eq hp' hp).mp hpi)]
    exact hb

end
end Complements.RoughBox
