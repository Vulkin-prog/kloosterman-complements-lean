module

public import KloostermanComplements.DividedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering a divisor of the row from a common rational approximation -/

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
variable {w : ℝ} {k : ℤ}

theorem coincidence (hm : 0 < M) (hn : 0 < N) (_hs : 0 < S)
    (hi : m ∈ dyad M) (hq : 0 < q) (hl : 12*q*S < N)
    (hj : |m*w-j| ≤ 4*S/N) (hk : |q*w-k| ≤ 4*q*S/(M*N)) : m*k = q*j := by
  have hp := hm.trans (mem_dyad.mp hi).1
  have ht := (mem_dyad.mp hi).2
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he : |(((m*k-q*j:ℤ)):ℝ)| < 1 := by
    rw [show (((m*k-q*j:ℤ)):ℝ) = q*(m*w-j)-m*(q*w-k) by push_cast;ring]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq']
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hj hq'.le)
      (mul_le_mul ht hk (abs_nonneg _) (by positivity))) ?_
    field_simp
    linarith
  have hi' : |m*k-q*j| < 1 := by exact_mod_cast he
  rw [abs_lt] at hi'
  omega

theorem common_num (he : m*k = q*j) :
    ∃ i : ℤ, (q.gcd m:ℤ)*k = q*i := by
  refine ⟨q.gcdA m*k+q.gcdB m*j,?_⟩
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_add,mul_assoc,mul_right_comm m,he]
  ring

theorem reduced (hq : 0 < q) (he : m*k = q*j) (hk : |q*w-k| ≤ 4*q*S/(M*N)) :
    Near ((q.gcd m:ℝ)*w) (packetRadius M N S (q.gcd m)) := by
  obtain ⟨i,hi⟩ := common_num he
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ha : (q.gcd m:ℝ)*k = q*i := by exact_mod_cast hi
  refine ⟨i,le_of_mul_le_mul_left ?_ hp⟩
  have hq' : 0 ≤ (q.gcd m:ℝ) := by positivity
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    show (q:ℝ)*(q.gcd m*w-i) = q.gcd m*(q*w-k) by rw [mul_sub,mul_sub,ha];ring,
    abs_mul,abs_of_nonneg hq']
  exact (mul_le_mul_of_nonneg_left hk hq').trans_eq (by unfold packetRadius;push_cast;ring)

omit [NeZero p] in
theorem divisor_arc (hm : 0 < M) (hn : 0 < N) (hs : 0 < S) (hl : 12*Q*S < N)
    (hi : m ∈ dyad M) (hw : window N S m ξ) (ha : regularArc M N S Q ξ) :
    ∃ k ∈ caps Q, (k:ℤ) ∣ m ∧ Near (k*frac ξ) (packetRadius M N S k) := by
  obtain ⟨q,hq,hu,k,hk⟩ := ha
  obtain ⟨j,hj⟩ := hw
  have he := coincidence hm hn hs hi hq (lt_of_le_of_lt (by gcongr) hl) hj hk
  have ht : (q.gcd m:ℝ) ≤ q := by exact_mod_cast Int.gcd_le_left m hq
  exact ⟨q.gcd m,mem_caps.mpr ⟨Int.gcd_pos_of_ne_zero_left m hq.ne',ht.trans hu⟩,
    Int.gcd_dvd_right q m,reduced hq he hk⟩

end Products

end
end
end Complements
