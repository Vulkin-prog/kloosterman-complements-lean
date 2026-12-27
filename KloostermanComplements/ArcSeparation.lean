module

public import KloostermanComplements.CyclicLift
public import KloostermanComplements.Gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row windows make a short arc much shorter -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
variable {ξ η c : ZMod p} {q m : ℤ} {M N S C r : ℝ}

def window (N S : ℝ) (m : ℤ) (ξ : ZMod p) :=
  Near (m*frac ξ) (4*S/N)

def arcLevel (q : ℤ) (ξ : ZMod p) := round (q*frac ξ)

theorem arc_size (hq : 0 < q) (ξ : ZMod p) :
    |(arcLevel q ξ:ℝ)| ≤ 2*q := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hv : 0 ≤ frac ξ ∧ frac ξ < 1 := Plane.Columns.Grid.node_bounds ξ
  have hh := abs_le.mp (abs_sub_round (q*frac ξ))
  have hl := mul_nonneg (show (0:ℝ) ≤ q by linarith) hv.1
  have ht := mul_le_of_le_one_right (show (0:ℝ) ≤ q by linarith) hv.2.le
  unfold arcLevel
  rw [abs_le]
  constructor <;> linarith [hh.1,hh.2]

theorem same_level (hq : 0 < q)
    (hξ : Near (q*frac (ξ+c)) (2*r)) (hη : Near (q*frac (η+c)) (2*r))
    (he : arcLevel q (ξ+c) = arcLevel q (η+c)) : Near (frac ξ-frac η) (4*r) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx : |q*frac (ξ+c)-(arcLevel q (ξ+c):ℝ)| ≤ 2*r := near_iff.mp hξ
  have hy : |q*frac (η+c)-(arcLevel q (η+c):ℝ)| ≤ 2*r := near_iff.mp hη
  rw [he] at hx
  have hh := (abs_sub ..).trans (add_le_add hx hy)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (zero_lt_one.trans_le hp)] at hh
  have he' : Near (frac (ξ+c) - frac (η+c) - (frac ξ-frac η)) 0 :=
    ((mod_add ξ c).sub (mod_add η c)).change (by ring) (by simp)
  exact (swap_near he').mp (Near.abs ((le_mul_of_one_le_left (abs_nonneg _) hp).trans
    (hh.trans_eq (by ring))))

omit [NeZero p] in
theorem refine_row (hm : 0 < M) (hi : m ∈ Amplification.dyad M) (hr : 16*M*r ≤ 1)
    (hn : Near (frac ξ-frac η) (4*r))
    (hx : window N S m ξ) (hy : window N S m η) :
    Near (frac ξ-frac η) (8*S/(M*N)) := by
  obtain ⟨hl,hu⟩ := Amplification.mem_dyad.mp hi
  have hp := hm.trans hl
  obtain ⟨k,hk⟩ := hn
  have he : Near (m*(frac ξ-frac η-k)) (8*S/N) :=
    ((hx.sub hy).sub (Near.int (m*k))).change (by rw [Int.cast_mul];ring) (le_of_eq (by ring))
  have hg : |(m:ℝ)*(frac ξ-frac η-k)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul hu hk (abs_nonneg _) (by positivity)).trans (by linarith)
  have ht := he.small hg
  rw [abs_mul,abs_of_pos hp] at ht
  refine ⟨k,le_of_mul_le_mul_left ?_ hm⟩
  exact ((mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)).trans ht).trans_eq
    (by field_simp)

theorem count_cluster {s : Finset (ZMod p)} (r : ℝ) (hr : r*p ≤ 8*C*S)
    (hcs : 1 ≤ 8*C*S) (h : ∀ i ∈ s, ∀ j ∈ s, Near (frac i-frac j) r) :
    (s.card:ℝ) ≤ 24*C*S := by
  rcases s.eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero];linarith
  refine (FreeNumerator.count_inj (fun i => centered (i-j) 0) ?_ ?_
    (Plane.axis_size hcs)).trans_eq (by ring)
  · intro i hi
    have hg : Near (frac (i-j)-0) r := by
      rw [sub_zero,swap_near (mod_sub i j)]
      exact h i hi j hj
    have ht := centered_bound hg
    rw [zero_mul,sub_zero] at ht
    exact Plane.mem_axis.mpr (ht.trans hr)
  · intro i _ k _ he
    exact sub_left_inj.mp ((centered_cast (i-j) 0).symm.trans (by rw [he,centered_cast]))

structure Resolution (p : ℕ) (M N S C : ℝ) : Prop where
  mp : 0 < M
  np : 0 < N
  scale : 1 ≤ S
  constant : 1 ≤ C
  grid : (p:ℝ) ≤ C*M*N

open Amplification

variable {ι : Type*} {s : Finset ι}

theorem arc_choices (ht : Resolution p M N S C) (hi : m ∈ dyad M)
    (hq : 0 < q) (hr : 16*M*r ≤ 1) (f : ι → ZMod p)
    (h : ∀ i ∈ s, window N S m (f i) ∧ Near (q*frac (f i+c)) (2*r)) :
    Ways s f (144*q*C*S) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hC := zero_lt_one.trans_le ht.constant
  have hS := zero_lt_one.trans_le ht.scale
  have hM := ht.mp
  have hN := ht.np
  have ha (x : ZMod p) (hx : x ∈ s.image f) : window N S m x ∧ Near (q*frac (x+c)) (2*r) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i hi
  have hc : 8*S/(M*N)*p ≤ 8*C*S := by
    exact (mul_le_mul_of_nonneg_left ht.grid (show 0 ≤ 8*S/(M*N) by positivity)).trans_eq
      (by field_simp)
  have he : 1 ≤ 8*C*S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) ht.constant) ht.scale
  have hu := ways (fun x : ZMod p => arcLevel q (x+c))
    (Plane.axis_size (show (1:ℝ) ≤ 2*q by linarith)) (s := s.image f)
    (fun x _ => Plane.mem_axis.mpr (arc_size hq _))
  refine (price ha hu (V := 24*C*S) (by positivity) ?_).trans_eq (by ring)
  intro x _ t hh
  refine count_cluster _ hc he ?_
  intro i hi' j hj'
  obtain ⟨⟨wi,ai⟩,ei⟩ := hh i hi'
  obtain ⟨⟨wj,aj⟩,ej⟩ := hh j hj'
  exact refine_row hM hi hr (same_level hq ai aj (ei.trans ej.symm)) wi wj

end Spectrum

end
end
end Complements
