module

public import KloostermanComplements.SignedSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of rational centers without first reducing the fractions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

def node (m a : ℕ) := (a:ℝ) / m

def close (H : ℕ) (x : ℝ) (ξ : ZMod p) :=
  distZ (frac ξ - x) ≤ 1/(4*(H:ℝ)^2)

theorem node_bounds (ha : a < m) : 0 ≤ node m a ∧ node m a < 1 := by
  have hm := Nat.zero_lt_of_lt ha
  unfold node
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩

theorem node_eq (hm : 0 < m) (hn : 0 < n) :
    node m a = node n b ↔ a*n = b*m := by
  unfold node
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

omit [NeZero p] in
theorem equal_node (ha : a < m) (hb : b < n) (hm : m ≤ H) (hn : n ≤ H)
    (hu : close H (node m a) ξ) (hv : close H (node n b) ξ) :
    a*n = b*m := by
  have hp := Nat.zero_lt_of_lt ha
  have hq := Nat.zero_lt_of_lt hb
  have hH := hp.trans_le hm
  obtain ⟨j,hj⟩ := (near_iff.mpr hu).sub (near_iff.mpr hv)
  rw [sub_sub_sub_cancel_left] at hj
  let r : ℤ := (b:ℤ)*m-(a:ℤ)*n-j*m*n
  have he : |(r:ℝ)| ≤ 1/2 := by
    have hg : ((m:ℝ)*n) ≤ (H:ℝ)^2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul hm hn
    have hr : (r:ℝ) = (node n b-node m a-j)*((m:ℝ)*n) := by
      unfold r node
      push_cast
      field_simp
    rw [hr,abs_mul,abs_of_pos (by positivity : 0 < (m:ℝ)*n)]
    refine (mul_le_mul hj hg (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  have hz : r = 0 := by
    by_contra ht
    have h₁ : (1:ℝ) ≤ |(r:ℝ)| := by exact_mod_cast Int.one_le_abs ht
    linarith
  have heq : node n b - node m a = j := by
    have hz' : (b:ℝ)*m-(a:ℝ)*n-j*m*n = 0 := by
      simpa only [r,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero] using
        congrArg (fun z : ℤ => (z:ℝ)) hz
    unfold node
    field_simp
    linarith
  obtain ⟨h₁,h₂⟩ := node_bounds ha
  obtain ⟨h₃,h₄⟩ := node_bounds hb
  have hj₁ : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have hj₂ : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  have hj₀ : j = 0 := by omega
  rw [hj₀,Int.cast_zero] at heq
  exact (node_eq hp hq).mp (sub_eq_zero.mp heq).symm

def coincidences (m n : ℕ) :=
  (range m ×ˢ range n).filter fun z => z.1*n = z.2*m

theorem coincidences_card (hm : 0 < m) :
    #(coincidences m n) ≤ Nat.gcd m n := by
  let d := m.gcd n
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  let f (z : ℕ × ℕ) := z.1*d/m
  have he (z : ℕ × ℕ) (hz : z ∈ coincidences m n) : f z*m = z.1*d := by
    have hu := (mem_filter.mp hz).2
    have hv : m ∣ z.1*n := by rw [hu];exact dvd_mul_left m z.2
    have hw := Nat.dvd_gcd (dvd_mul_left m z.1) hv
    rw [Nat.gcd_mul_left] at hw
    exact Nat.div_mul_cancel hw
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (card_range d).le
  · intro z hz
    have hr := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
    apply mem_range.mpr
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le m)
    rw [he z hz,mul_comm d]
    exact Nat.mul_lt_mul_of_pos_right hr hd
  intro z hz w hw h
  have hu : z.1 = w.1 := by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [← he z hz,← he w hw,h]
  refine Prod.ext hu (Nat.eq_of_mul_eq_mul_right hm ?_)
  rw [← (mem_filter.mp hz).2,← (mem_filter.mp hw).2,hu]

end Peaks

end
end
end Complements
