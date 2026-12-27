module

public import KloostermanComplements.PeakRows
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing row estimates on the multiples of each denominator -/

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

def caps (Q : ℝ) := Icc 1 ⌊Q⌋₊

theorem mem_caps {k : ℕ} : k ∈ caps Q ↔ 0 < k ∧ (k:ℝ) ≤ Q := by
  rw [caps,mem_Icc]
  by_cases hk : k = 0
  · simp [hk]
  rw [Nat.le_floor_iff' hk]
  rfl

theorem caps_count (hq : 0 ≤ Q) : ((caps Q).card:ℝ) ≤ Q := by
  simp only [caps,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le hq

theorem caps_sum (hq : 1 ≤ Q) : ∑ k ∈ caps Q, (k:ℝ)⁻¹ ≤ 1+log Q := by
  simpa only [caps,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_floor_le_one_add_log Q hq

theorem mul_rows (hp : 0 < q) :
    m ∈ dyad (M/q) ↔ q*m ∈ dyad M := by
  have hh : (0:ℝ) < q := by exact_mod_cast hp
  rw [mem_dyad,mem_dyad,div_lt_iff₀ hh,← mul_div_assoc,le_div_iff₀ hh,Int.cast_mul,mul_comm (q:ℝ)]

theorem divide_rows (hp : 0 < q) (F : ℤ → ℝ) :
    (∑ m ∈ dyad M, if q ∣ m then F m else 0) = ∑ u ∈ dyad (M/q), F (q*u) := by
  rw [← sum_filter]
  refine sum_bij' (fun m _ => m/q) (fun u _ => q*u) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hi,hj⟩ := mem_filter.mp hm
    rwa [mul_rows hp,Int.mul_ediv_cancel' hj]
  · exact fun u hu => mem_filter.mpr ⟨(mul_rows hp).mp hu,dvd_mul_right _ _⟩
  · exact fun m hm => Int.mul_ediv_cancel' (mem_filter.mp hm).2
  · exact fun u _ => Int.mul_ediv_cancel_left u hp.ne'
  intro m hm
  rw [Int.mul_ediv_cancel' (mem_filter.mp hm).2]

omit [NeZero p] in
theorem derivative_mul (g : ZMod p → ℂ) (θ : ZMod p) (q i : ℤ) :
    derivative g θ (q*i) = derivative g (θ*(q:ZMod p)) i := by
  simp only [derivative,Int.cast_mul,mul_assoc]

def packetRadius (M N S : ℝ) (q : ℤ) := 4*q*S/(M*N)

def localPeak (M N S B b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) (m q : ℤ) :=
  if q ∣ m then peak (M/q) N (B^4) b (packetRadius M N S q) q (m/q) (derivative g θ m)
  else 0

def minorWeight (M N S B Q b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) (m : ℤ) :=
  ∑ k ∈ caps Q, localPeak M N S B b g θ m k

theorem local_nonneg (m q : ℤ) : 0 ≤ localPeak M N S B b g θ m q := by
  unfold localPeak
  split
  · exact peak_nn ..
  exact le_rfl

theorem minor_nonneg (m : ℤ) : 0 ≤ minorWeight M N S B Q b g θ m :=
  sum_nonneg fun _ _ => local_nonneg ..

theorem local_total (hp : 0 < q)
    (ht : PacketRoom p (M/q) N B (packetRadius M N S q))
    (hg : UnitBound g) (θ : ZMod p) (b : ℝ) :
    ∑ m ∈ dyad M, localPeak M N S B b g θ m q ≤ 6600*M/B*(q:ℝ)⁻¹ := by
  unfold localPeak
  rw [divide_rows hp]
  simp only [Int.mul_ediv_cancel_left _ hp.ne',derivative_mul]
  exact (peak_total ht hg (θ*(q:ZMod p)) b q).trans_eq (by ring)

theorem minor_sum (hm : 0 < M) (hb : 0 < B) (hq : 1 ≤ Q)
    (ht : ∀ k ∈ caps Q, PacketRoom p (M/(k:ℤ)) N B (packetRadius M N S k))
    (hg : UnitBound g) (θ : ZMod p) (b : ℝ) :
    ∑ m ∈ dyad M, minorWeight M N S B Q b g θ m ≤ 6600*M/B*(1+log Q) := by
  unfold minorWeight
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (caps_sum hq) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hi : 0 < (k:ℤ) := by exact_mod_cast (mem_caps.mp hk).1
  simpa only [Int.cast_natCast] using local_total hi (ht k hk) hg θ b

end Products

end
end
end Complements
