module

public import KloostermanComplements.ModelFractions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # At most one reduced fraction has a near lift -/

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
open FreeNumerator (units unit_card unit_iff den_dvd den_pos denom numer num_unit num_frac)
variable {s v : RationalPoint}

theorem difference_integer (hs : s ∈ fractions R) (hv : v ∈ fractions R)
    (he : Near (rationalPoint s-rationalPoint v) (arcRadius R+arcRadius R)) :
    ∃ k : ℤ, rationalPoint s-rationalPoint v = k := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_fractions.mp hs).1
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp (mem_fractions.mp hv).1
  have hd : 0 < (s.1:ℝ) := by exact_mod_cast h₁
  have hq : 0 < (v.1:ℝ) := by exact_mod_cast h₃
  have hr : 0 < (R:ℝ) := hd.trans_le (Nat.cast_le.mpr h₂)
  let m : ℤ := s.2*(v.1:ℤ)-v.2*(s.1:ℤ)-k*s.1*v.1
  have hm : (m:ℝ) = (rationalPoint s-rationalPoint v-k)*(s.1*v.1) := by
    unfold m rationalPoint
    push_cast
    field_simp
  have hn : m = 0 := by
    apply integer_small
    rw [hm,abs_mul,abs_of_pos (mul_pos hd hq)]
    have hu : (s.1:ℝ)*v.1 ≤ (R:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul (Nat.cast_le.mpr h₂) (Nat.cast_le.mpr h₄) hq.le hr.le
    refine (mul_le_mul hk hu (by positivity) ((abs_nonneg _).trans hk)).trans_lt ?_
    unfold arcRadius
    field_simp
    norm_num
  rw [hn,Int.cast_zero] at hm
  exact ⟨k,sub_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_right (by positivity))⟩

theorem single_central (hs : s ∈ fractions R) (hv : v ∈ fractions R)
    (he : Near (ξ-rationalPoint s) (arcRadius R))
    (hf : Near (ξ-rationalPoint v) (arcRadius R)) : s = v := by
  have h := hf.sub he
  rw [sub_sub_sub_cancel_left] at h
  obtain ⟨k,hk⟩ := difference_integer hs hv h
  obtain ⟨h₁,h₂⟩ := fraction_range hs
  obtain ⟨h₃,h₄⟩ := fraction_range hv
  have ht := integer_small (n := k) (by rw [abs_lt];constructor <;> linarith)
  rw [ht,Int.cast_zero] at hk
  exact fraction_injective hs hv (sub_eq_zero.mp hk)

open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

theorem signal_period (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X T θ : ℝ) (i : ℕ) (k : ℤ) :
    response g Ψ X T θ i = response g Ψ X T (θ-k) i := by
  apply tsum_congr
  intro h
  rw [signal,signal,← additive_period (θ*h) ((-k)*h),Int.cast_mul,Int.cast_neg,
    show (θ-k)*h = θ*h+(-(k:ℝ))*h by ring]

theorem central_near (hp : Parameters X T B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hr : 0 < R) (hR : (R:ℝ)^2 ≤ T) (hθ : Near θ ((R:ℝ)/X)) (hi : i ∈ sourceBand X) :
    ‖response (𝓕 w₀) Ψ X T θ i - 1‖ ≤ 52*B*C/R := by
  obtain ⟨k,hk⟩ := hθ
  rw [signal_period _ _ _ _ _ _ k]
  exact central hp hw hr hR hk hi

end FourierModel

end
end
end Complements
