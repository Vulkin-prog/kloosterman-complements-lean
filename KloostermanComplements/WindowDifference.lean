module

public import KloostermanComplements.ArcSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized horizontal differences and their averaged regular mass -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {U : ℝ} {F : ℤ → ZMod p → ℂ}

def screen (h : ℕ) (M N S b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) :=
  sheet h (dyad M) (windowed N S b g θ)

omit [NeZero h] in
theorem screen_unit (hw : Width p (S/N)) (hg : UnitBound g) (h : ℕ)
    (M b : ℝ) (θ : ZMod p) : UnitBound (screen h M N S b g θ) :=
  sheet_unit h (fun i _ => windowed_unit hw hg b θ i)

omit [NeZero h] [NeZero p] in
theorem shifted_unit (hv : UnitBound V) (i : ℤ) : UnitBound (shifted V i) := by
  intro z
  rw [shifted,pos_star,Pi.star_apply,norm_star]
  exact hv.diff _ _

omit [NeZero h] [NeZero p] in
theorem shifted_sheet (h : ℕ) (s : Finset ℤ) (F : ℤ → ZMod p → ℂ) (i : ℤ) :
    shifted (sheet h s F) i = sheet h s (fun m => deltaPlus (F m) (i:ZMod p)) := by
  funext z
  simp only [shifted,sheet,deltaPlus,Prod.fst_add,Prod.snd_add,add_zero]
  split <;> simp

omit [NeZero h] in
theorem localized (hw : Width p (S/N)) (M b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) (i : ℤ) :
    Localized M N S (shifted (screen h M N S b g θ) i) := by
  unfold screen
  rw [shifted_sheet]
  intro z ξ hz
  obtain ⟨hi,he⟩ := sheet_live hz
  refine ⟨hi,?_⟩
  rw [ft_horizontal] at he
  obtain ⟨α,_,hα⟩ := exists_ne_zero_of_sum_ne_zero he
  have ha := left_ne_zero_of_mul hα
  have hu := (windowed_support hw b g θ (height z)).sub (left_ne_zero_of_mul ha)
    (star_ne_zero.mp (right_ne_zero_of_mul ha))
  rwa [sub_sub_cancel] at hu

omit [NeZero h] in
theorem single_row (hp : 0 < M) (hh : 4*M < h) (hi : m ∈ dyad M)
    (Q b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) (i : ℤ) :
    Spectrum.single M N S Q (shifted (screen h M N S b g θ) i) m =
      ∑ ξ ∈ arcs p M N S Q, ‖ft (deltaPlus (windowed N S b g θ m) (i:ZMod p)) ξ‖^2 := by
  have he := height_eq hi hp hh
  have hx : height (m:ZMod h) ∈ dyad M := he.symm ▸ hi
  unfold Spectrum.single screen wt arcs
  rw [shifted_sheet,sum_filter]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sheet_ft hx,he]
  simp [flag,mul_ite]

omit [NeZero h] in
theorem regular_energy (hh : 4*M < h) (hu : M ≤ U) (hU : 1 ≤ U) (hp : 32*U ≤ p)
    (hr : Resolution p M N S C) (hw : Width p (S/N)) (hc : Cover M N S (B^4) Q)
    (hg : UnitBound g) (b : ℝ) (θ : ZMod p) :
    (𝔼 y ∈ Plane.axis U, arcEnergy M N S Q (shifted (screen h M N S b g θ) y)) ≤
      3072*C*S * 𝔼 m ∈ dyad M, packetBill M N S B Q b g θ m := by
  have hp' := zero_lt_one.trans_le hr.constant
  have hs := zero_lt_one.trans_le hr.scale
  unfold arcEnergy
  rw [expect_comm,mul_expect]
  refine expect_le_expect fun m hm => ?_
  simp_rw [single_row hr.mp hh hm]
  rw [expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (covered_row hc hm hw hg b θ) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun ξ _ => short_difference hu hU hp hr hm (windowed_support hw b g θ m) ξ

end Products

end
end
end Complements
