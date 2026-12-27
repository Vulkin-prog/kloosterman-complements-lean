module

public import KloostermanComplements.Families
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Grouping lines in a fixed number of ranges -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

namespace Frame
variable {p r n : ℕ} {l : Fin r → Point} {W J : ℝ} {t : Finset (Frame p)}

structure Band (t : Finset (Frame p)) (l : Fin r → Point) (W J : ℝ) : Prop where
  separate : distinct t
  good : ∀ B ∈ t, B.unblocked l
  fits : ∀ B ∈ t, B.Fits (2*J*√p)
  card : (t.card:ℝ) ≤ 9 * W^2 * p / J^2

def rank (B : Frame p) (W : ℝ) :=
  if h : ∃ i : ℕ, √p ≤ W^i * size B.b then Nat.find h else 0

theorem ranked (hw : 1 ≤ W) {B : Frame p} (h : B.keep l (W^n)) :
    B.rank W ≤ n ∧ √p ≤ W^(B.rank W) * size B.b ∧
      size B.b ≤ W * √p / W^(B.rank W) := by
  have he : ∃ i : ℕ, √p ≤ W^i * size B.b := ⟨n,h.2⟩
  rw [rank,dite_eq_left he]
  refine ⟨Nat.find_min' he h.2, Nat.find_spec he,?_⟩
  have hw' : 0 < W := by linarith
  rw [le_div_iff₀ (by positivity)]
  cases hf : Nat.find he with
  | zero =>
    rw [pow_zero,mul_one]
    exact B.short.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hw)
  | succ i =>
    have he' : W^i * size B.b < √p := lt_of_not_ge (Nat.find_min he (by omega))
    rw [pow_succ]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he'.le hw'.le)

theorem group_band (ht : distinct t) (hw : 1 ≤ W) (n i : ℕ) :
    Band ((t.filter (fun B => B.keep l (W^n))).filter (fun B => B.rank W = i)) l W (W^i) := by
  let a := (t.filter (fun B => B.keep l (W^n))).filter (fun B => B.rank W = i)
  have ha : distinct a := ht.sub fun _ hb => (mem_filter.mp (mem_filter.mp hb).1).1
  have hk (B : Frame p) (hB : B ∈ a) :
      B.unblocked l ∧ √p ≤ W^i * size B.b ∧ size B.b ≤ W*√p/W^i := by
    have hh := (mem_filter.mp (mem_filter.mp hB).1).2
    rw [← (mem_filter.mp hB).2]
    exact ⟨hh.1,(ranked hw hh).2⟩
  refine ⟨ha,fun B hb => (hk B hb).1,
    fun B hb => B.fits_of_index (one_le_pow₀ hw) (hk B hb).2.1,?_⟩
  refine (ha.card fun B hb => (hk B hb).2.2).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,← mul_assoc]

theorem combine [Fact p.Prime] {s : Finset Point} {S M : ℝ} (n : ℕ)
    (hw : 1 ≤ W) (hS : (p:ℝ) ≤ S) (hs : s ⊆ square S)
    (hl : ∀ i, red p (perp (l i)) ≠ 0)
    (g : Point → ℂ) (hg : ∀ v ∈ visible s, ‖g v‖ ≤ 1)
    (bound : ∀ J : ℝ, 1 ≤ J → J ≤ W^n → ∀ t : Finset (Frame p), Band t l W J →
      ‖∑ B ∈ t, ∑ v ∈ B.points s, g v‖ ≤ M) :
    ‖∑ v ∈ visible s, g v‖ ≤
      ((n:ℝ)+1)*M + (r + 9*p/(W^n)^2)*(36*S^2/p) := by
  obtain ⟨t,ht,hi⟩ := family (p := p) s
  let G (B : Frame p) := ∑ v ∈ B.points s, g v
  let a := t.filter (fun B => B.keep l (W^n))
  let c := t.filter (fun B => ¬ B.keep l (W^n))
  have eq : ∑ v ∈ visible s, g v = (∑ B ∈ a, G B) + ∑ B ∈ c, G B :=
    (partition ht hi g).trans (sum_filter_add_sum_filter_not t _ G).symm
  rw [eq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have hm : ∀ B ∈ a, rank B W ∈ range (n+1) :=
      fun B hb => mem_range.mpr (Nat.lt_succ_of_le (ranked hw (mem_filter.mp hb).2).1)
    rw [← sum_fiberwise_of_maps_to hm]
    have hn (i : ℕ) (hi : i ∈ range (n+1)) : W^i ≤ W^n :=
      pow_le_pow_right₀ hw (Nat.le_of_lt_succ (mem_range.mp hi))
    refine (bounded_sum _ _ M fun i h => bound _ (one_le_pow₀ hw) (hn i h) _
      (group_band ht hw n i)).trans_eq ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
  · have hu (B : Frame p) (_ : B ∈ c) : ‖G B‖ ≤ 36*S^2/p := by
      refine (bounded_sum _ g 1 fun v hv => hg _ (mem_filter.mp hv).1).trans ?_
      rw [mul_one]
      exact B.point_count hS hs
    have hz : 0 < W^n := pow_pos (by linarith) _
    exact (bounded_sum _ _ _ hu).trans
      (mul_le_mul_of_nonneg_right (discarded ht hl hz) (by positivity))

end Frame

end Plane

end
end
end Complements
