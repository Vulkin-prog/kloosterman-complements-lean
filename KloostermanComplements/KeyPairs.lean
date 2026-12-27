module

public import KloostermanComplements.FourOnColumn
public import FreeNumerator.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy over a key and expansion into ordered pairs -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ} {M : ℝ}

def matching (s : Finset ι) (key : ι → κ) :=
  (s ×ˢ s).filter fun z => key z.1 = key z.2

theorem mem_matching {z : ι × ι} {key : ι → κ} :
    z ∈ matching s key ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ key z.1 = key z.2 := by
  rw [matching,mem_filter,mem_product,and_assoc]

def doubled (F : ι → ℂ) (z : ι × ι) := F z.1 * conj (F z.2)

theorem grouped (key : ι → κ) (hh : ∀ i ∈ s, key i ∈ t) (u : κ → ℂ) (F : ι → ℂ) :
    ∑ i ∈ s, u (key i) * F i =
      ∑ a ∈ t, u a * ∑ i ∈ s with key i = a, F i := by
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem doubled_sum (key : ι → κ) (hh : ∀ i ∈ s, key i ∈ t) (F : ι → ℂ) :
    ∑ z ∈ matching s key, doubled F z =
      ((∑ a ∈ t, ‖∑ i ∈ s with key i = a, F i‖^2:ℝ):ℂ) := by
  have ha (z : ι × ι) (hz : z ∈ matching s key) : key z.1 ∈ t :=
    hh _ (mem_matching.mp hz).1
  rw [← sum_fiberwise_of_maps_to ha,Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : ((matching s key).filter fun z => key z.1 = a) =
      (s.filter fun i => key i = a) ×ˢ (s.filter fun i => key i = a) := by
    ext z
    simp only [mem_filter,mem_matching,mem_product]
    exact ⟨fun ⟨⟨hx,hy,hxy⟩,he⟩ => ⟨⟨hx,he⟩,hy,hxy.symm.trans he⟩,
      fun ⟨⟨hx,ha⟩,hy,hb⟩ => ⟨⟨hx,hy,ha.trans hb.symm⟩,ha⟩⟩
  rw [he,sum_product,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_sum];rfl

theorem square_by (key : ι → κ) (hh : ∀ i ∈ s, key i ∈ t) (ht : (t.card:ℝ) ≤ M)
    (u : κ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (F : ι → ℂ) :
    ‖∑ i ∈ s, u (key i) * F i‖^2 ≤ M * ‖∑ z ∈ matching s key, doubled F z‖ := by
  rw [grouped key hh,doubled_sum key hh,Complex.norm_real,Real.norm_eq_abs]
  exact (square_mean_le _ _ _ hu).trans
    (mul_le_mul ht (le_abs_self _) (by positivity) ((Nat.cast_nonneg _).trans ht))

theorem trim [DecidableEq ι] {u : Finset ι} (h : u ⊆ s) (F : ι → ℂ) (hf : ∀ i ∈ s, ‖F i‖ ≤ 1)
    (hh : ((s \ u).card:ℝ) ≤ M) :
    ‖∑ i ∈ s, F i‖ ≤ M + ‖∑ i ∈ u, F i‖ := by
  rw [← sum_sdiff h]
  refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans ?_
  have he := sum_le_card_nsmul (s \ u) (fun i => ‖F i‖) 1
    (fun i hi => hf i (mem_sdiff.mp hi).1)
  simpa only [nsmul_eq_mul,mul_one] using he.trans (by simpa using hh : _ ≤ M)

end Amplification

end
end
end Complements
