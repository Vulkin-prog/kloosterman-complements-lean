module

public import KloostermanComplements.FullDifference
public import KloostermanComplements.LineCount
public import FreeNumerator.ScalePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting bounded integer products with a prescribed residue -/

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

structure Modulus (p : ℕ) (M N C S : ℝ) : Prop where
  hm : 2 ≤ M
  mn : M ≤ N
  hc : 1 ≤ C
  lower : M*N ≤ C*p
  upper : (p:ℝ) ≤ C*M*N
  scale : FreeNumerator.Scale (M*N) S

def rectangle (M N : ℝ) := (Plane.axis (2*N)).erase 0 ×ˢ dyad M
def times (z : ℤ × ℤ) := z.1*z.2
def residue (θ : ZMod p) (z : ℤ × ℤ) := θ*(times z:ZMod p)

variable {z z' : ℤ × ℤ}
omit [NeZero p] in
theorem pair_bounds (hp : Modulus p M N C S) (hz : z ∈ rectangle M N) :
    times z ≠ 0 ∧ z.1 ≠ 0 ∧ |(times z:ℝ)| ≤ 4*M*N := by
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  obtain ⟨ha,hb⟩ := mem_erase.mp hl
  obtain ⟨hx,hy⟩ := mem_dyad.mp hr
  have hm : 0 < M := by linarith [hp.hm]
  have hn := hm.trans_le hp.mn
  have hm' : (0:ℤ) < z.2 := by exact_mod_cast hm.trans hx
  refine ⟨mul_ne_zero ha hm'.ne',ha,?_⟩
  rw [times,Int.cast_mul,abs_mul,abs_of_pos (hm.trans hx)]
  exact (mul_le_mul (Plane.mem_axis.mp hb) hy (hm.trans hx).le (by positivity)).trans_eq (by ring)

theorem product_cell (hp : Modulus p M N C S) (hz : z ∈ rectangle M N) :
    (times z/(p:ℤ)) ∈ Plane.axis (8*C) := by
  have ht := zero_lt_one.trans_le hp.hc
  have hq : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hs : |(times z:ℝ)| ≤ 4*C*p := by linarith [(pair_bounds hp hz).2.2,hp.lower]
  exact Plane.mem_axis.mpr ((Plane.cell_bound (by nlinarith [hp.hc] : (p:ℝ) ≤ 4*C*p)
    hs).trans_eq (by field_simp;norm_num))

omit [NeZero p] in
theorem product_divisors (hp : Modulus p M N C S) (hz : z ∈ rectangle M N) :
    ((FreeNumerator.signs (times z)).card:ℝ) ≤ 2*S := by
  have ht := (pair_bounds hp hz).2.2
  refine FreeNumerator.card_signs (hp.scale.tau ?_)
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hx := hp.scale.base
  refine ht.trans ?_
  have hi := pow_le_pow_right₀ hp.scale.xone (by decide : 3 ≤ 256)
  have he : 4 ≤ (M*N)^2 := by nlinarith
  exact le_trans (le_of_eq (by ring : 4*M*N = 4*(M*N)))
    ((mul_le_mul_of_nonneg_right he hp.scale.xpos.le).trans (by rw [← pow_succ];exact hi))

omit [NeZero p] in
theorem product_count [Fact p.Prime] (hp : Modulus p M N C S) (hθ : θ ≠ 0) (ξ : ZMod p) :
    (((rectangle M N).filter (fun z => residue θ z = ξ)).card:ℝ) ≤ 24*C*(2*S) := by
  have hc := zero_lt_one.trans_le hp.hc
  have hs := hp.scale.one
  have he : 1 ≤ 8*C := by linarith [hp.hc]
  let P (z : ℤ × ℤ) := z ∈ rectangle M N ∧ residue θ z = ξ
  refine price (P := P) (fun _ hz => mem_filter.mp hz)
    (ways (fun z => times z/(p:ℤ)) ((Plane.axis_size he).trans_eq (by ring : 3*(8*C) = 24*C))
      (fun z hz => product_cell hp (mem_filter.mp hz).1)) (by positivity) ?_
  intro a ha s ht
  have hi (z) (hz : z ∈ s) : times z = times a := by
    have hh := (ht z hz).1.2.trans ha.2.symm
    exact Plane.cell_injective (ht z hz).2 (mul_left_cancel₀ hθ hh)
  refine FreeNumerator.count_inj Prod.fst ?_ ?_ (product_divisors hp ha.1)
  · intro z hz
    refine (FreeNumerator.mem_signs (pair_bounds hp ha.1).1).mpr ?_
    rw [← hi z hz]
    exact dvd_mul_right _ _
  intro z hz t ht' he
  have hh := (hi z hz).trans (hi t ht').symm
  unfold times at hh
  rw [← he] at hh
  exact Prod.ext he (mul_left_cancel₀ (pair_bounds hp (ht z hz).1.1).2.1 hh)

end Products

end
end
end Complements
