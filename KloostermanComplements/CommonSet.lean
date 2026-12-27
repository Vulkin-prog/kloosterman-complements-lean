module

public import KloostermanComplements.DividedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common frequency set for every row and every denominator -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}

def common (p : ℕ) [NeZero p] (M N Z Q : ℝ) :=
  (caps (Q*Z^37)).biUnion fun k => disk p (2*Z^41*Q/(M*N)) 0 k

theorem mem_common :
    β ∈ common p M N Z Q ↔
      ∃ k ∈ caps (Q*Z^37), Near (k*frac β) (2*Z^41*Q/(M*N)) := by
  simp only [common,mem_biUnion,mem_disk,sub_zero,Int.cast_natCast]

omit [NeZero p] in
theorem cast_nonzero {k : ℕ} (hp : L < p) (hk : k ∈ caps L) : (k : ZMod p) ≠ 0 := by
  have ha := mem_caps.mp hk
  have ht : k < p := by exact_mod_cast ha.2.trans_lt hp
  exact fun he => ht.not_ge (Nat.le_of_dvd ha.1 ((ZMod.natCast_eq_zero_iff _ _).mp he))

theorem disk_zero_count [Fact p.Prime] {k : ℕ} (hk : (k:ZMod p) ≠ 0)
    (hr : r*p ≤ L) (hl : 1 ≤ L) : ((disk p r 0 k).card:ℝ) ≤ 3*L := by
  refine FreeNumerator.count_inj (fun ξ => centered ((k:ZMod p)*ξ) 0) ?_ ?_ (Plane.axis_size hl)
  · intro ξ hi
    have hh := (move_near (mod_mul k ξ) 0).mpr (mem_disk.mp hi)
    have ht := centered_bound hh
    simp only [Int.cast_natCast,zero_mul,sub_zero] at ht
    exact Plane.mem_axis.mpr (ht.trans hr)
  intro ξ _ η _ he
  have hi := congrArg (fun z : ℤ => (z:ZMod p)) he
  simp only [centered_cast] at hi
  exact mul_left_cancel₀ hk hi

theorem common_count [Fact p.Prime] (hm : 0 < M) (hn : 0 < N)
    (hc : 1 ≤ C) (hz : 1 ≤ Z) (hq : 1 ≤ Q) (hg : (p:ℝ) ≤ C*M*N) (hp : Q*Z^37 < p) :
    ((common p M N Z Q).card:ℝ) ≤ 6*C*Q^2*Z^78 := by
  have hc' := zero_lt_one.trans_le hc
  have hz' := zero_lt_one.trans_le hz
  have hq' := zero_lt_one.trans_le hq
  have hh : 2*Z^41*Q/(M*N)*p ≤ 2*Z^41*Q*C := by
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by field_simp)
  have he : 1 ≤ 2*Z^41*Q*C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ hz)) hq) hc
  unfold common
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have hi := sum_le_card_nsmul _ _ _ (fun k (hk : k ∈ caps (Q*Z^37)) =>
    disk_zero_count (cast_nonzero hp hk) hh he)
  rw [nsmul_eq_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right (caps_count (by positivity))
    (by positivity)).trans_eq (by ring))

theorem common_error (hm : 0 < M) (hn : 0 < N) (hs : 0 < S)
    (hz : 1 ≤ Z) (hl : 4*S ≤ Z) (hp : 0 < q) (hq : (q:ℝ) ≤ Q)
    (hv : (i:ℝ) ≤ Z^37) :
    Z^41/(M/q*N) + i*packetRadius M N S q ≤ 2*Z^41*Q/(M*N) := by
  have ht : (0:ℝ) < q := by exact_mod_cast hp
  have he := zero_lt_one.trans_le hz
  have h₁ : i*(4*S) ≤ Z^41 := by
    refine (mul_le_mul hv hl (by positivity) (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hz (by decide)
  have h₂ : Z^41*q+i*(4*S)*q ≤ 2*Z^41*Q := by
    linarith [mul_le_mul_of_nonneg_right h₁ ht.le,mul_le_mul_of_nonneg_left hq
      (show 0 ≤ Z^41 by positivity)]
  exact le_trans (le_of_eq (by unfold packetRadius;field_simp))
    (div_le_div_of_nonneg_right h₂ (by positivity))

theorem common_member (hm : 0 < M) (hn : 0 < N) (hs : 0 < S)
    (hz : 1 ≤ Z) (hl : 4*S ≤ Z) (hp : 0 < q) (hq : (q:ℝ) ≤ Q)
    (ha : Simple Z (Z^41/(M/q*N)) (q*frac α))
    (hk : β ∈ disk p (packetRadius M N S q) (q*frac α) q) :
    β ∈ common p M N Z Q := by
  obtain ⟨i,hi,hu,he⟩ := ha
  have ht : (0:ℝ) < i := by exact_mod_cast hi
  have hq' : (0:ℝ) < q := by exact_mod_cast hp
  have hy : 0 < q*i := mul_pos hp hi
  have hc : ((q*i).toNat:ℝ) = (q:ℝ)*i := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hy.le,Int.cast_mul]
  refine mem_common.mpr ⟨(q*i).toNat,mem_caps.mpr ⟨by omega,?_⟩,?_⟩
  · rw [hc]
    exact mul_le_mul hq hu ht.le (hq'.le.trans hq)
  rw [hc]
  have hw := he.add ((mem_disk.mp hk).mul i)
  rw [abs_of_pos ht] at hw
  exact hw.change (by ring) (common_error hm hn hs hz hl hp hq hu)

end Products

end
end
end Complements
