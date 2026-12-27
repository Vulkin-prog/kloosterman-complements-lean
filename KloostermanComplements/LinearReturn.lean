module

public import KloostermanComplements.OneLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A linear recurrence estimate with a single inverse density loss -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M D u v w : ℝ} {a b p q : ℤ} {s : Finset ℤ}

theorem distant_hit (hq : 0 < (q:ℝ)) (hd : 0 < D) (hm : 12*D ≤ M)
    (hs : M/D ≤ s.card) (h : ∀ i ∈ s, q ∣ i-a) :
    ∃ b ∈ s, M/(12*D)*q ≤ |(b:ℝ)-a| := by
  by_contra! hh
  have hp : 0 < M := by linarith
  have hr := (one_le_div (by positivity : 0 < 12*D)).mpr hm
  have ht := separated (s := s) (fun z : ℤ => z-a) hq hr (fun i hi => by
    rw [Int.cast_sub];exact (hh i hi).le)
    fun i hi j hj hn => (le_abs_self (q:ℝ)).trans (gap_of_dvd hn (dvd_sub (h i hi) (h j hj)))
  have he := hs.trans (ht.finish fun _ _ _ _ hg => sub_left_inj.mp hg)
  linarith [div_pos hp hd,show M/(12*D) = M/D/12 by ring]

theorem level_refine (hq : Approximates M u p q) (ha : Hits M u v w a) (hb : Hits M u v w b)
    (he : level u v p q b = level u v p q a) :
    |(q:ℝ)*u-p| * |(b:ℝ)-a| ≤ 2*q*w := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have h := congrArg (Int.cast (R := ℝ)) he
  simp only [level,Int.cast_sub,Int.cast_mul] at h
  have hh : ((q:ℝ)*u-p)*(b-a) = (q:ℝ)*
      (((u*b+v)-round (u*b+v))-((u*a+v)-round (u*a+v))) := by linarith
  rw [← abs_mul,hh,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (show |u*b+v-round (u*b+v)| ≤ w from near_iff.mp hb.near)
      (show |u*a+v-round (u*a+v)| ≤ w from near_iff.mp ha.near))) hp.le).trans_eq (by ring)

/-- Frequencies are lifted to the real line. All hits lie on a single integral
level with spacing divisible by q. Both the denominator bound and the error
cost only D when there are at least M/D hits. -/
theorem linear_return (hd : 0 < D) (hm : 12*D ≤ M) (hw : 4096*D*w ≤ 1)
    (hs : M/D ≤ s.card) (h : ∀ i ∈ s, Hits M u v w i) :
    ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ 1024*D ∧ Near (q*u) (24*D*w/M) := by
  have hp : 0 < M := by linarith
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast (div_pos hp hd).trans_le hs)
  have hl : 1 ≤ M := by
    by_contra! hn
    have hu : (s.card:ℝ) ≤ 3*(2:ℝ) :=
      (Nat.cast_le.mpr (card_le_card (fun i hi => Plane.mem_axis.mpr
        ((h i hi).loc.trans (by linarith))))).trans (Plane.axis_size (by norm_num))
    linarith [(le_div_iff₀ hd).mpr hm]
  obtain ⟨p,q,hq⟩ := rational_direction hl u
  have hu := level_den hq hp hd h hs hw
  have he (i : ℤ) (hi : i ∈ s) := common_level hq hu hw (h i hi) (h a ha)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  obtain ⟨b,hb,hb'⟩ := distant_hit hq' hd hm hs (fun i hi => level_dvd hq (he i hi))
  refine ⟨q,hq.pos,hu,p,?_⟩
  have ht := (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans
    (level_refine hq (h a ha) (h b hb) (he b hb))
  field_simp at ht ⊢
  linarith

end Rows

end
end
end Complements
