module

public import KloostermanComplements.SievedMean
public import KloostermanComplements.PairMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short translations of a row in a moving window, without a logarithmic loss -/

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
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}

theorem close_contact (ks : KernelSize p k U) (hu : M ≤ U) (hm : 0 < M) (hi : m ∈ dyad M)
    (ha : Near (m*frac α-b) (2*(S/N))) (hb : Near (m*frac β-b) (2*(S/N)))
    (ht : tent k (α-β) ≠ 0) : Near (frac α-frac β) (4*S/(M*N)) := by
  obtain ⟨i,he,hj⟩ := tent_support ht
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hn : Near (frac α-frac β) (k/p) :=
    (swap_near (mod_sub α β)).mp ((swap_near (mod_repr i he)).mpr
      (Near.abs (by rw [abs_div,abs_of_pos hp];exact div_le_div_of_nonneg_right hj hp.le)))
  obtain ⟨j,hj⟩ := hn
  obtain ⟨hl,hm'⟩ := mem_dyad.mp hi
  have hmp := hm.trans hl
  have hh : |m*(frac α-frac β-j)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos hmp]
    refine (mul_le_mul hm' hj (abs_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith [ks.small,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k)]
  have he' : Near (m*(frac α-frac β-j)) (4*S/N) :=
    ((ha.sub hb).sub (Near.int (m*j))).change (by rw [Int.cast_mul];ring) (le_of_eq (by ring))
  have hs := he'.small hh
  rw [abs_mul,abs_of_pos hmp] at hs
  refine ⟨j,le_of_mul_le_mul_left ?_ hm⟩
  exact ((mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)).trans hs).trans_eq (by field_simp)

theorem row_contacts (ks : KernelSize p k U) (hu : M ≤ U) (hr : Resolution p M N S C)
    (hi : m ∈ dyad M) (hn : narrow N S b m W) (ha : ft W α ≠ 0) :
    ((contacts k (univ.filter fun ξ => ft W ξ ≠ 0) α).card:ℝ) ≤ 24*C*S := by
  have hc := zero_lt_one.trans_le hr.constant
  have hs := zero_lt_one.trans_le hr.scale
  have hm := hr.mp
  have hN := hr.np
  have ht (β : ZMod p) (hβ : β ∈ contacts k (univ.filter fun ξ => ft W ξ ≠ 0) α) :
      Near (frac α-frac β) (4*S/(M*N)) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hβ
    exact close_contact ks hu hm hi (hn α ha) (hn β (mem_filter.mp h).2) h'
  refine count_cluster (8*S/(M*N)) ?_ ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hr.grid (by positivity)).trans_eq (by field_simp)
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hr.constant) hr.scale
  intro i hi j hj
  exact ((ht j hj).sub (ht i hi)).change (by ring) (le_of_eq (by ring))

theorem short_difference (hu : M ≤ U) (hU : 1 ≤ U) (hp : 32*U ≤ p)
    (hr : Resolution p M N S C) (hi : m ∈ dyad M) (hn : narrow N S b m W) (ξ : ZMod p) :
    (𝔼 y ∈ Plane.axis U, ‖ft (deltaPlus W (y:ZMod p)) ξ‖^2) ≤ 3072*C*S*overlap W ξ := by
  let A (α : ZMod p) := ft W α*star (ft W (α-ξ))
  let s := univ.filter fun α => ft W α ≠ 0
  have ks := finite_size hU hp
  have ha : ∀ α, A α ≠ 0 → α ∈ s := fun α he => mem_filter.mpr
    ⟨mem_univ _,left_ne_zero_of_mul he⟩
  have he := large_sieve ks ha (fun _ hx => row_contacts ks hu hr hi hn (mem_filter.mp hx).2)
  simp_rw [ft_horizontal]
  refine he.trans_eq ?_
  simp only [A,overlap,norm_mul,norm_star,mul_pow]
  ring

end Products

end
end
end Complements
