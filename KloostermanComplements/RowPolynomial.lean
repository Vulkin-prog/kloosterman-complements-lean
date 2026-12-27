module

public import KloostermanComplements.NoWrap
public import KloostermanComplements.QuadraticReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row window gives a quadratic condition on the affine approximation -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M Z : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
  {s t : Finset ℤ} {A : ℤ → Finset ℤ}
variable {r j : ℤ} {u v : ℝ}
variable {l m : ℝ}

theorem TwoSteps.polynomial (h : TwoSteps M Z a α f t r j u v)
    (hw : ∀ i ∈ t, Near (i*f i-b) (Z/M))
    (hf : ∀ i ∈ t, Near (r*f i-(l*i+m)) (320000*Z^11/M^2)) :
    QuadHits M (loss Z) (10^6*Z^11/M) l m (-r*b) t := by
  have hm := h.mp
  have hz := h.zp
  refine ⟨h.loss_one,?_,by positivity,?_,h.subset,h.count,?_⟩
  · exact le_trans (le_of_eq (by unfold loss;ring))
      (h.top (k := 20) (by decide) (C := 10^35) (by norm_num))
  · rw [← mul_div_assoc,div_le_iff₀ hm,one_mul]
    exact le_trans (le_of_eq (by unfold loss;ring))
      (h.top (k := 46) (by decide) (C := 10^73) (by norm_num))
  intro i hi
  have he := (hw i hi).mul_le r h.short
  have ha := (hf i hi).mul_le i (dyad_abs h.mone (h.subset hi))
  refine (he.sub ha).change (by ring) ?_
  rw [← mul_div_assoc,show 2*M*(320000*Z^11/M^2) = 640000*Z^11/M by field_simp;ring,
    ← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith [pow_le_pow_right₀ h.zone (by decide : 2 ≤ 11),sq_nonneg Z]) hm.le

theorem Near.abs_coeff {x w : ℝ} {a : ℤ} (h : Near (a*x) w) :
    Near ((|a|:ℤ)*x) w := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha];exact h
  · rw [abs_of_nonpos ha,Int.cast_neg,neg_mul];exact h.neg

theorem TwoSteps.common (h : TwoSteps M Z a α f t r j u v)
    (hw : ∀ i ∈ t, Near (i*f i-b) (Z/M)) :
    ∃ k : ℤ, 0 < k ∧ (k:ℝ) ≤ 10^68*Z^36 ∧
      ∀ i ∈ t, Near (k*f i) (10^73*Z^46/M^2) := by
  have hm := h.mp
  have hz := h.zp
  obtain ⟨l,m,hf⟩ := h.affine
  obtain ⟨q,hq,hb,hl,hm'⟩ := (h.polynomial hw hf).simultaneous
  have hq' : |(q:ℝ)| ≤ 10^16*loss Z^7 := by
    rw [abs_of_pos (by exact_mod_cast hq)];exact hb
  have hr : r ≠ 0 := by
    have hh := h.positive
    intro he
    norm_num [he] at hh
  refine ⟨|q*r|,abs_pos.mpr (mul_ne_zero hq.ne' hr),?_,?_⟩
  · rw [Int.cast_abs,Int.cast_mul,abs_mul]
    have hn := zero_lt_one.trans_le h.loss_one
    refine (mul_le_mul hq' h.short (abs_nonneg _) (by positivity)).trans ?_
    unfold loss
    linarith [show 0 ≤ Z^36 by positivity]
  intro i hi
  apply Near.abs_coeff
  have hy := (hf i hi).mul_le q hq'
  have hu := hl.mul_le i (dyad_abs h.mone (h.subset hi))
  refine ((hy.add hu).add hm').change (by push_cast;ring) ?_
  unfold loss
  field_simp
  norm_num

theorem Graph.common (h : Graph M Z a α b f g s A) :
    ∃ t : Finset ℤ, t ⊆ s ∧ M/loss Z ≤ t.card ∧
      ∃ k : ℤ, 0 < k ∧ (k:ℝ) ≤ 10^68*Z^36 ∧
        ∀ i ∈ t, Near (k*f i) (10^73*Z^46/M^2) := by
  obtain ⟨t,ht,_,_,_,_,he⟩ := h.two_steps
  exact ⟨t,ht,he.count,he.common fun i hi => h.window _ (ht hi)⟩

end Rows

end
end
end Complements
