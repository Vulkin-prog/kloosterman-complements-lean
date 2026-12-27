module

public import KloostermanComplements.ActualModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A direct minor-arc criterion from two simultaneous near coincidences -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}

def Minor (X : ℝ) (R : ℕ) (ξ : ℝ) :=
  ∀ d ∈ Icc 1 R, ∀ n : ℤ, (R:ℝ)/X < |ξ - n/d|

theorem Minor.signed (hξ : Minor X R ξ) (hm : m ≠ 0) (hR : |(m:ℝ)| ≤ R) (n : ℤ) :
    (R:ℝ)/X < |ξ - (n:ℝ)/m| := by
  have hcast : (m.natAbs:ℝ) = |(m:ℝ)| := by
    rw [← Int.cast_natCast m.natAbs,Int.natCast_natAbs,Int.cast_abs]
  have hd : m.natAbs ∈ Icc 1 R :=
    mem_Icc.mpr ⟨Int.natAbs_pos.mpr hm,Nat.cast_le.mp (hcast.le.trans hR)⟩
  by_cases hp : 0 ≤ (m:ℝ)
  · simpa only [hcast,abs_of_nonneg hp] using hξ _ hd n
  simpa only [hcast,abs_of_neg (not_le.mp hp),Int.cast_neg,neg_div_neg_eq] using hξ _ hd (-n)

theorem integer_small (hn : |(n:ℝ)| < 1) : n = 0 := by
  by_contra he
  exact hn.not_ge (by exact_mod_cast (show 1 ≤ |n| from abs_pos.mpr he))

theorem common_rational {a b : ℤ} (hL : 0 < L)
    (hu : 4*U ≤ L) (hm : |(m:ℝ)| ≤ U) (hn : |(n:ℝ)| ≤ U)
    (ha : |(m:ℝ)*ξ-a| ≤ 1/L) (hb : |(n:ℝ)*ξ-b| ≤ 1/L) :
    a*n = b*m := by
  apply sub_eq_zero.mp
  apply integer_small
  have he : ((a*n-b*m:ℤ):ℝ) = m*(n*ξ-b)-n*(m*ξ-a) := by push_cast; ring
  rw [he]
  refine (abs_sub ..).trans_lt ?_
  rw [abs_mul,abs_mul]
  have hw : 0 ≤ U := (abs_nonneg _).trans hm
  refine (add_le_add (mul_le_mul hm hb (abs_nonneg _) hw)
    (mul_le_mul hn ha (abs_nonneg _) hw)).trans_lt ?_
  field_simp
  linarith

theorem Minor.diameter (hξ : Minor (U*V) R ξ) (hr : 0 < R)
    (hu : 0 < U) (hv : 0 < V) (huv : U ≤ V) (hL : 4*V ≤ L)
    (hm : |(m:ℝ)| ≤ U) (hn : |(n:ℝ)| ≤ U)
    (hm' : m ≠ 0) (hmR : |(m:ℝ)| ≤ R)
    (ha : Near (m*ξ) (1/L)) (hb : Near (n*ξ) (1/L)) :
    |(n:ℝ)| ≤ U/R := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hl : 0 < L := by linarith
  have he := common_rational hl (by linarith) hm hn ha hb
  have h : (n:ℝ)*(ξ-a/m) = n*ξ-b := by
    have hm₀ : (m:ℝ) ≠ 0 := by exact_mod_cast hm'
    have h' : (a:ℝ)*n = b*m := by exact_mod_cast he
    field_simp
    linarith
  rw [← h,abs_mul] at hb
  have hx := (mul_le_mul_of_nonneg_left (hξ.signed hm' hmR a).le
    (abs_nonneg (n:ℝ))).trans hb
  have hx' := hx.trans (one_div_le_one_div_of_le hv (by linarith))
  field_simp at hx' ⊢
  exact hx'

end FourierModel

end
end
end Complements
