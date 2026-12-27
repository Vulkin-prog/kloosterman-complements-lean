module

public import KloostermanComplements.ShortAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite large sieve with the local number of frequencies -/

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

def synthesis (W : ZMod p → ℂ) (y : ZMod p) :=
  ∑ α, W α*wave α y

theorem expand_sq (W : ZMod p → ℂ) (y : ZMod p) :
    (‖synthesis W y‖^2:ℝ) =
      ∑ α, ∑ β, (W α*star (W β)*wave (α-β) y).re := by
  simp_rw [← Complex.re_sum]
  rw [Plane.re_square]
  unfold synthesis
  rw [star_sum,sum_mul]
  refine congrArg Complex.re (sum_congr rfl fun α _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun β _ => by rw [star_mul,wave_sub];ring

theorem weighted_sq (k : ℕ) (W : ZMod p → ℂ) :
    ∑ y, weight k y * ‖synthesis W y‖^2 =
      ∑ α, ∑ β, tent k (α-β) * (W α*star (W β)).re := by
  simp_rw [expand_sq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  have he (y : ZMod p) :
      weight k y * (W α*star (W β)*wave (α-β) y).re =
        ((weight k y:ℂ)*wave (α-β) y * (W α*star (W β))).re := by
    rw [mul_assoc (weight k y:ℂ),mul_comm (wave (α-β) y),Complex.re_ofReal_mul]
  simp_rw [he]
  rw [← Complex.re_sum,← sum_mul,tent_expansion,Complex.re_ofReal_mul]

theorem tent_unit (ks : KernelSize p k U) (ξ : ZMod p) : tent k ξ ≤ 1 := by
  rw [← abs_of_nonneg (tent_nn ..),← Real.norm_eq_abs,← Complex.norm_real,← tent_expansion]
  refine (norm_sum_le_of_le _ ?_).trans_eq (weight_mass ks.pos ks.bound.2)
  intro y _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn ..),wave_norm,mul_one]

theorem pair_square (x y : ℂ) : (x*star y).re ≤ (‖x‖^2+‖y‖^2)/2 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_star];nlinarith [sq_nonneg (‖x‖-‖y‖)]

def contacts (k : ℕ) (s : Finset (ZMod p)) (α : ZMod p) :=
  s.filter (fun β => tent k (α-β) ≠ 0)

theorem tent_degree (ks : KernelSize p k U) (s : Finset (ZMod p)) (α : ZMod p) :
    ∑ β ∈ s, tent k (α-β) ≤ (contacts k s α).card := by
  rw [← sum_filter_of_ne (p := fun β => tent k (α-β) ≠ 0) (fun _ _ h => h)]
  exact (sum_le_card_nsmul _ _ _ (fun β _ => tent_unit ks _)).trans_eq (by simp [contacts])

theorem row_sieve (ks : KernelSize p k U) {s : Finset (ZMod p)}
    (hw : ∀ α, W α ≠ 0 → α ∈ s)
    (hc : ∀ α ∈ s, ((contacts k s α).card:ℝ) ≤ L) :
    ∑ y, weight k y * ‖synthesis W y‖^2 ≤ L * ∑ α, ‖W α‖^2 := by
  let H (α β : ZMod p) := tent k (α-β)*(W α*star (W β)).re
  let G (α β : ZMod p) := tent k (α-β)*‖W α‖^2
  have he : (∑ α, ∑ β, H α β) = ∑ α ∈ s, ∑ β ∈ s, H α β := by
    have hu (α) (ha : α ∉ s) : W α = 0 := by by_contra hh;exact ha (hw _ hh)
    refine (sum_subset (subset_univ s) (f := fun α => ∑ β, H α β)
      (fun α _ ha => by simp [H,hu α ha])).symm.trans ?_
    exact sum_congr rfl fun α _ => (sum_subset (subset_univ s)
      (fun β _ hb => by simp [H,hu β hb])).symm
  have hi : ∑ α ∈ s, ∑ β ∈ s, G α β ≤ L * ∑ α, ‖W α‖^2 := by
    rw [← sum_subset (subset_univ s) (f := fun α => ‖W α‖^2)
      (fun α _ ha => by simp [show W α = 0 by by_contra h;exact ha (hw α h)])]
    rw [mul_sum]
    refine sum_le_sum fun α hα => ?_
    unfold G
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((tent_degree ks s α).trans (hc α hα)) (sq_nonneg _)
  have hj : ∑ α ∈ s, ∑ β ∈ s, G β α ≤ L * ∑ α, ‖W α‖^2 := by rw [sum_comm];exact hi
  rw [weighted_sq]
  refine he.le.trans ?_
  refine le_trans ?_ (show ((∑ α ∈ s, ∑ β ∈ s, G α β) +
    ∑ α ∈ s, ∑ β ∈ s, G β α)/2 ≤ L * ∑ α, ‖W α‖^2 by linarith)
  simp_rw [← sum_add_distrib,sum_div]
  refine sum_le_sum fun α _ => sum_le_sum fun β _ => ?_
  have hh : tent k (β-α) = tent k (α-β) := by rw [← tent_neg,neg_sub]
  unfold H G
  rw [hh,← mul_add,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pair_square ..) (tent_nn ..)

theorem large_sieve (ks : KernelSize p k U) {s : Finset (ZMod p)}
    (hw : ∀ α, W α ≠ 0 → α ∈ s)
    (hc : ∀ α ∈ s, ((contacts k s α).card:ℝ) ≤ L) :
    (𝔼 m ∈ Plane.axis U, ‖synthesis W (m:ZMod p)‖^2) ≤ 128*L * ∑ α, ‖W α‖^2 := by
  rw [mul_assoc]
  exact (short_mean ks (F := fun y => ‖synthesis W y‖^2) fun _ => sq_nonneg _).trans
    (mul_le_mul_of_nonneg_left (row_sieve ks hw hc) (by norm_num))

end Products

end
end
end Complements
