module

public import KloostermanComplements.RowSheet
public import KloostermanComplements.MinorTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous control of one narrow frequency packet in each minor row -/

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

def disk (p : ℕ) [NeZero p] (r b : ℝ) (q : ℤ) :=
  univ.filter (fun ξ : ZMod p => Near (q*frac ξ-b) r)

def portion (V : ZMod p → ℂ) (r b : ℝ) (q : ℤ) :=
  ∑ ξ ∈ disk p r b q, ‖ft V ξ‖^2

theorem mem_disk : ξ ∈ disk p r b q ↔ Near (q*frac ξ-b) r := by
  simp only [disk,mem_filter,mem_univ,true_and]

theorem portion_nn (V : ZMod p → ℂ) (r b : ℝ) (q : ℤ) : 0 ≤ portion V r b q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem portion_le {V : ZMod p → ℂ} (hv : UnitBound V) (r b : ℝ) (q : ℤ) :
    portion V r b q ≤ 1 :=
  le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (disk p r b q))
    (fun _ _ _ => sq_nonneg _)) (mass hv)

theorem portion_bound (hr : Width p r) (V : ZMod p → ℂ) (b : ℝ) (q : ℤ) :
    portion V r b q ≤ 6*captured r b q V := capture hr b q V fun _ hx => mem_disk.mp hx

theorem minor_total (ht : Strip h T M) (hb : 0 < B) (hs : Minor M N (B^4) b s f)
    (hr : 8*r ≤ B^4/(M*N)) (hw : Width p r)
    (hg : UnitBound g) (θ : ZMod p) (q : ℤ) :
    ∑ i ∈ s, portion (derivative g θ i) r (f i) q ≤ 6600*M/B := by
  have hn := ht.ne.1
  let F := tubeRow g θ r f (fun _ => q)
  have he := minor_bound ht hb hs (show 4*(2*r) ≤ B^4/(M*N) by linarith)
    (tube_constant hw g θ h s f q)
    (sheet_unit h (fun i _ => tubeRow_unit hw hg θ f (fun _ => q) i))
    (sheet_confined h hs.sub F) hg θ 0
  rw [gain_mean ht.mp ht.lower hs.sub] at he
  have hh : (0:ℝ) < h := by linarith [ht.mp,ht.lower]
  have hi := sum_le_sum (s := s) fun i _ => portion_bound hw (derivative g θ i) (f i) q
  refine hi.trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp he) (by norm_num : (0:ℝ) ≤ 6)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.upper (by positivity))
      (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring))

end Products

end
end
end Complements
