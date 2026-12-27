module

public import KloostermanComplements.Popularity
public import KloostermanComplements.LinearReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Many row differences with a simultaneous small denominator -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

structure QuadHits (M D w l u v : ℝ) (s : Finset ℤ) : Prop where
  density : 1 ≤ D
  large : 10^7*D^4 ≤ M
  nonneg : 0 ≤ w
  narrow : 10^18*D^7*w ≤ 1
  subset : s ⊆ dyad M
  count : M/D ≤ s.card
  near : ∀ i ∈ s, Near (l*(i:ℝ)^2 + u*i + v) w

variable {M D w l u v : ℝ} {a b j r : ℤ} {s : Finset ℤ}

namespace QuadHits
variable (h : QuadHits M D w l u v s)
include h

theorem dp : 0 < D := zero_lt_one.trans_le h.density
theorem one : 1 ≤ M := by linarith [h.large,one_le_pow₀ (n := 4) h.density]
theorem mp : 0 < M := zero_lt_one.trans_le h.one

theorem diff_hits (hi : a ∈ repeated s j) :
    Hits M (2*l*j) (l*(j:ℝ)^2+u*j) (2*w) a := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  refine ⟨dyad_abs h.one (h.subset ha),?_⟩
  exact ((h.near _ hb).sub (h.near _ ha)).change (by push_cast;ring) (le_of_eq (by ring))

theorem first_approx (hj : M/(6*D^2) ≤ (repeated s j).card) :
    ∃ r : ℤ, 0 < r ∧ (r:ℝ) ≤ 6144*D^2 ∧ Near ((2*r*l)*j) (288*D^2*w/M) := by
  have hd := h.dp
  have hh : 12*(6*D^2) ≤ M := by
    linarith [h.large,pow_le_pow_right₀ h.density (by decide : 2 ≤ 4),sq_nonneg D]
  have hw : 4096*(6*D^2)*(2*w) ≤ 1 := by
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.density (by decide : 2 ≤ 7)) h.nonneg
    linarith [h.narrow,mul_nonneg (sq_nonneg D) h.nonneg]
  obtain ⟨r,hr,hb,he⟩ := linear_return (by positivity) hh hw hj (fun _ hi => h.diff_hits hi)
  exact ⟨r,hr,by linarith,he.change (by ring) (le_of_eq (by ring))⟩

theorem common_r :
    ∃ r : ℤ, 0 < r ∧ (r:ℝ) ≤ 6144*D^2 ∧
      ∃ t : Finset ℤ, M/(10^5*D^4) ≤ t.card ∧
      ∀ j ∈ t, Hits M (2*r*l) 0 (288*D^2*w/M) j := by
  have hd := h.dp
  have hm := h.mp
  obtain ⟨r,hr,hh⟩ := many_shifts h.one hd h.subset h.count
  let b := (Plane.axis (6144*D^2)).filter (0 < ·)
  have hc : (b.card:ℝ) ≤ 18432*D^2 := by
    have ht : 1 ≤ 6144*D^2 := by linarith [one_le_pow₀ (n := 2) h.density]
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans ((Plane.axis_size ht).trans_eq (by ring))
  have hl : 18432*D^2*(M/(10^5*D^4)) ≤ (r.card:ℝ) := by
    refine le_trans ?_ hr
    field_simp
    norm_num
  have hn : r.Nonempty := card_pos.mp (by exact_mod_cast (show 0 < M/(4*D^2) by positivity).trans_le hr)
  have ha (j : ℤ) (hj : j ∈ r) : ∃ k ∈ b, Hits M (2*k*l) 0 (288*D^2*w/M) j := by
    obtain ⟨h1,h2⟩ := hh j hj
    obtain ⟨k,hk,hb,he⟩ := h.first_approx h2
    exact ⟨k,mem_filter.mpr ⟨Plane.mem_axis.mpr (by rw [abs_of_pos (by exact_mod_cast hk)];exact hb),hk⟩,
      ⟨h1.trans (by linarith),by rwa [add_zero]⟩⟩
  obtain ⟨k,hk,t,ht,hg⟩ := one_value (by positivity) hc hl hn ha
  obtain ⟨hb,hk⟩ := mem_filter.mp hk
  exact ⟨k,hk,(le_abs_self _).trans (Plane.mem_axis.mp hb),t,ht,fun i hi => (hg i hi).2⟩

end QuadHits

end Rows

end
end
end Complements
