module

public import KloostermanComplements.FrameCount
public import KloostermanComplements.WeightedTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Detecting a rational frequency on the single opposite face -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a x y d : ℤ} {α ξ ζ β : ZMod p}

def regularArc (M N S Q : ℝ) (ζ : ZMod p) :=
  ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ Q ∧ Near (q*frac ζ) (4*q*S/(M*N))

structure Detection (h : ℕ) (M N S Z Q r : ℝ) (q : ℤ) : Prop where
  hz : Threshold 4 Z
  hm : Z^49 ≤ M
  hh : 4*M < h
  hn : M ≤ N
  hs : 1 ≤ S
  hq : 0 < q
  upper : q*Z^37 ≤ Q
  error : 4*M*r + 4*q*S/N ≤ Z/M
  radix : 0 ≤ r

namespace Detection

variable (hd : Detection h M N S Z Q r q)
include hd

omit [NeZero h] in
theorem one : 1 ≤ M := hd.hz.marker hd.hm

omit [NeZero h] in
theorem mp : 0 < M := zero_lt_one.trans_le hd.one

omit [NeZero h] [NeZero p] in
theorem scaled (hw : window N S a α) :
    Near (a*(q*frac α)-0) (Z/M) := by
  have hp := hd.mp
  have hr := hd.radix
  have hq : (0:ℝ) < q := by exact_mod_cast hd.hq
  have he := hw.mul q
  rw [abs_of_pos hq] at he
  refine he.change (by ring) ?_
  exact (le_of_eq (by ring : (q:ℝ)*(4*S/N) = 4*q*S/N)).trans
    ((le_add_of_nonneg_left (by positivity)).trans hd.error)

omit [NeZero h] in
theorem gate (he : d = x+y-a) (hi : d ∈ dyad M)
    (hw : window N S d β)
    (hf : Near (q*frac (α-ξ-ζ+β)) (2*r)) :
    Near (fourth 0 a x y (q*frac α) (q*frac ξ) (q*frac ζ)) (Z/M) := by
  have he' : Near (frac (α-ξ-ζ+β) - (frac α - frac ξ - frac ζ + frac β)) 0 :=
    (((mod_add (α-ξ-ζ) β).add (mod_sub (α-ξ) ζ)).add (mod_sub α ξ)).change
      (by ring) (by simp)
  have he'' : Near (q*(frac α-frac ξ-frac ζ+frac β)) (2*r) :=
    (swap_near ((he'.mul q).change (by ring) (by simp))).mp hf
  have hq : (0:ℝ) < q := by exact_mod_cast hd.hq
  have ht := ((hw.mul q).sub (he''.mul_le d (dyad_abs hd.one hi)))
  rw [abs_of_pos hq] at ht
  exact ht.change (by unfold fourth;rw [← he];ring) ((le_of_eq (by ring)).trans hd.error)

omit [NeZero h] [NeZero p] in
theorem recognize (hi : y ∈ dyad M) (hw : window N S y ζ)
    (hr : Simple Z (Z^47/M^2) (q*frac ζ)) : regularArc M N S Q ζ := by
  obtain ⟨v,hv,hv',he⟩ := hr
  have hz := zero_lt_one.trans_le hd.hz.one
  have hm := hd.mp
  have hq := hd.hq
  have hp : (0:ℝ) < (v*q:ℤ) := by exact_mod_cast mul_pos hv hq
  refine ⟨v*q,mul_pos hv hq,?_,?_⟩
  · rw [Int.cast_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans hd.upper
  rw [← mul_assoc,← Int.cast_mul] at he
  obtain ⟨j,hj⟩ := he
  have hy := (mem_dyad.mp hi).1
  have hsmall : |(y:ℝ)*(((v*q:ℤ):ℝ)*frac ζ-j)| ≤ 1/2 := by
    rw [abs_mul]
    refine (mul_le_mul (dyad_abs hd.one hi) hj (abs_nonneg _) (by positivity)).trans ?_
    have ht : 4*Z^47 ≤ M := by
      refine le_trans ?_ hd.hm
      rw [show 49 = 2+47 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right ((show 4 ≤ Z by linarith [hd.hz.big]).trans
        (le_self_pow₀ hd.hz.one (by decide))) (by positivity)
    field_simp
    linarith
  have ht := ((hw.mul (v*q)).sub (Near.int (y*j)))
  rw [abs_of_pos hp,Int.cast_mul y,add_zero] at ht
  have hc := (ht.change (show ((v*q:ℤ):ℝ)*(y*frac ζ)-y*j =
    y*(((v*q:ℤ):ℝ)*frac ζ-j) by ring) le_rfl).small hsmall
  rw [abs_mul,abs_of_pos (hm.trans hy)] at hc
  refine ⟨j,le_of_mul_le_mul_left ?_ hm⟩
  exact ((mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)).trans hc).trans_eq
    (by field_simp)

end Detection

end Spectrum

end
end
end Complements
