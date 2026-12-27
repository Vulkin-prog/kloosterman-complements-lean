module

public import KloostermanComplements.PeakSeparation
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The square mass of the unreduced rational frequencies -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

def unitMass (k m : ℕ) : ℝ := if k ∣ m then (m:ℝ)⁻¹ else 0

def harmonicMass (H : ℕ) : ℝ := ∑ m ∈ Icc 1 H, (m:ℝ)⁻¹

theorem harmonic_nn (H : ℕ) : 0 ≤ harmonicMass H :=
  sum_nonneg fun _ _ => by positivity

theorem harmonic_upper (H : ℕ) : harmonicMass H ≤ 1 + log H := by
  simpa only [harmonicMass,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log H

theorem unitMass_nn (k m : ℕ) : 0 ≤ unitMass k m := by
  unfold unitMass
  split <;> positivity

theorem multiple_total (hk : 0 < k) (H : ℕ) :
    (∑ m ∈ Icc 1 H, unitMass k m) ≤ (k:ℝ)⁻¹ * harmonicMass H := by
  let t := (Icc 1 H).filter fun m => k ∣ m
  have hs : t.image (fun m => m/k) ⊆ Icc 1 H := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,hd⟩ := mem_filter.mp hm
    obtain ⟨hp,hq⟩ := mem_Icc.mp hu
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hk,(Nat.div_le_self _ _).trans hq⟩
  have hi : Set.InjOn (fun m : ℕ => m/k) t := by
    intro x hx y hy he
    change x/k = y/k at he
    exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
      ((congrArg (· * k) he).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  have hr := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (m:ℝ)⁻¹) hs
    (fun _ _ _ => by positivity)
  rw [sum_image hi] at hr
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ (k:ℝ)⁻¹))
  simp only [unitMass,← sum_filter,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have he : (k:ℝ) * ((m/k:ℕ):ℝ) = m := by
    exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hm).2
  rw [← mul_inv,he]

theorem gcd_point (hm : m ∈ Icc 1 H) (n : ℕ) :
    (m:ℝ)⁻¹ * (n:ℝ)⁻¹ * Nat.gcd m n ≤
      ∑ k ∈ Icc 1 H, (k:ℝ) * (unitMass k m * unitMass k n) := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp hm
  have h₁ := Nat.gcd_dvd_left m n
  have h₂ := Nat.gcd_dvd_right m n
  have hd : Nat.gcd m n ∈ Icc 1 H :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hp,(Nat.le_of_dvd hp h₁).trans hq⟩
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun k : ℕ => (k:ℝ)*(unitMass k m*unitMass k n))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (unitMass_nn _ _) (unitMass_nn _ _))) hd)
  rw [unitMass,unitMass,ite_eq_left h₁,ite_eq_left h₂,mul_comm]

theorem gcd_energy (H : ℕ) :
    (∑ m ∈ Icc 1 H, ∑ n ∈ Icc 1 H,
      (m:ℝ)⁻¹ * (n:ℝ)⁻¹ * Nat.gcd m n) ≤ harmonicMass H ^ 3 := by
  refine (sum_le_sum fun m hm => sum_le_sum fun n _ => gcd_point hm n).trans ?_
  have he (m : ℕ) :
      (∑ n ∈ Icc 1 H, ∑ k ∈ Icc 1 H, (k:ℝ)*(unitMass k m*unitMass k n)) =
        ∑ k ∈ Icc 1 H, (k:ℝ)*(unitMass k m*(∑ n ∈ Icc 1 H, unitMass k n)) := by
    rw [sum_comm]
    simp only [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  have hw : harmonicMass H^3 = ∑ k ∈ Icc 1 H, (k:ℝ)⁻¹ * harmonicMass H^2 := by
    rw [← sum_mul,← show harmonicMass H = ∑ k ∈ Icc 1 H, (k:ℝ)⁻¹ from rfl]
    ring
  rw [hw]
  refine sum_le_sum fun k hk => ?_
  have hp : 0 < k := (mem_Icc.mp hk).1
  have hn := sum_nonneg (s := Icc 1 H) (fun m _ => unitMass_nn k m)
  rw [← mul_sum,← sum_mul,← sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (multiple_total hp H) 2)
    (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

end Peaks

end
end
end Complements
