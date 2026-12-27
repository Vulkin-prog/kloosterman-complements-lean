module

public import KloostermanComplements.AxisWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A complete average with periodic coefficients and linear weights -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles
open scoped BigOperators

variable {p d r : ℕ} [Fact p.Prime] {u v : Residue p} {A B : Fin r → Point}
    {f g : Fin r → ℤ → ℂ} {ψ : AddChar (ZMod p) ℂ} {c : ZMod p}
    {w : Residue d → ℂ}

def pairTerm (u v : Residue p) (A B : Fin r → Point) (f g : Fin r → ℤ → ℂ)
    (w : Residue d → ℂ) (ψ : AddChar (ZMod p) ℂ) (c : ZMod p) (x : Point) :=
  w (red d x) * (kernel ψ c (project u x) (project v x) * (factor A f x * factor B g x))

theorem unit_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (h : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans h

theorem pairTerm_bound (u v : Residue p) (A B : Fin r → Point) (hf : small f) (hg : small g)
    (hw : ∀ a, ‖w a‖ ≤ 1) (ψ : AddChar (ZMod p) ℂ) (c : ZMod p) (x : Point) :
    ‖pairTerm u v A B f g w ψ c x‖ ≤ 1 := by
  simp only [pairTerm, norm_mul]
  exact unit_mul (hw _) (by positivity) (unit_mul (kernel_bound _ _ _ _)
    (by positivity) (unit_mul (hf.factor_bound _ _) (norm_nonneg _) (hg.factor_bound _ _)))

def cubeBound (p r : ℕ) := ((6*2^r:ℝ) / p) ^ ((↑(4^r:ℕ):ℝ)⁻¹)

theorem cubeBound_nonneg (p r : ℕ) : 0 ≤ cubeBound p r := by unfold cubeBound; positivity

omit [Fact p.Prime] in
theorem cubeBound_bound {a : ℝ} (ha : 0 ≤ a) (h : a ^ (4^r:ℕ) ≤ (6*2^r:ℝ)/p) :
    a ≤ cubeBound p r := by
  have H := Real.rpow_le_rpow (pow_nonneg ha _) h (by positivity : 0 ≤ (↑(4^r:ℕ):ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast ha (by positivity)] at H

theorem offset_average (hr : 0 < r) (hd : (d:ZMod p) ≠ 0)
    (ha : Aligned u v A) (hb : Aligned v u B) (hf : small f) (hg : small g)
    (hw : ∀ a, ‖w a‖ ≤ 1) (hψ : ψ.IsPrimitive) (hc : c ≠ 0) (x : Point) :
    ‖𝔼 t, pairTerm u v A B f g w ψ c (x+offset d u v A B t)‖ ≤ cubeBound p r := by
  let L := Rectangles.join A B
  let F := Rectangles.join f g
  let W (i : Fin (r+r)) (t : Fin (r+r) → ZMod p) :=
    F i (dot (L i) (x+offset d u v A B t))
  have hs (i t) : ‖W i t‖ ≤ 1 := hf.join hg i _
  have hm (i) : MissesBoxCoordinate (W i) i := by
    intro t z
    exact congrArg (F i) (walk_missing (x := x) d (targets r r u v) L t i z)
  have he (t : Fin (r+r) → ZMod p) :
      pairTerm u v A B f g w ψ c (x+offset d u v A B t) =
        w (red d x) * (panel r r (kernel ψ c) (project u x) (project v x) t * ∏ i, W i t) := by
    rw [pairTerm,red_add,show red d (offset d u v A B t) = 0 from walk_period _ _ _ _,
      add_zero, project_add, project_add, first_projection hd ha hb, second_projection hd ha hb,
      ← factor_join]
    rfl
  simp_rw [he]
  rw [← mul_expect, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (cubeBound_bound (norm_nonneg _) ?_)
  simpa only [ZMod.card] using balanced_cancellation hψ hc hr (project u x) (project v x) W hs hm

/-- The nonparallel case in the expanded Cauchy square, with explicit boundary cost. -/
theorem interlaced_sum (hr : 0 < r) (hd : (d:ZMod p) ≠ 0)
    (ha : Aligned u v A) (hb : Aligned v u B) (hf : small f) (hg : small g)
    (hw : ∀ a, ‖w a‖ ≤ 1) (hψ : ψ.IsPrimitive) (hc : c ≠ 0)
    {s : Finset Point} {L R : ℝ} (hs : Filled s) (H : s ⊆ square L) (hl : 1 ≤ L)
    (ha' : ∀ i, A i ∈ square R) (hb' : ∀ i, B i ∈ square R) :
    ‖∑ x ∈ s, pairTerm u v A B f g w ψ c x‖ ≤
      9*L^2*cubeBound p r + 24*r*L*p*d*R := by
  refine (hs.transfer H hl (offset d u v A B) (offset_size d u v ha' hb') _
    (pairTerm_bound u v A B hf hg hw ψ c) (cubeBound_nonneg p r)
    (fun x _ => offset_average hr hd ha hb hf hg hw hψ hc x)).trans_eq ?_
  push_cast
  ring

def invOrder (r : ℕ) := ((4:ℝ)^r)⁻¹

theorem invOrder_pos (r : ℕ) : 0 < invOrder r := by unfold invOrder; positivity

theorem cubeBound_eq (p r : ℕ) :
    cubeBound p r = (6*2^r:ℝ) ^ invOrder r * (p:ℝ) ^ (-invOrder r) := by
  unfold cubeBound invOrder
  push_cast
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv]

end Plane

end
end
end Complements
