module

public import KloostermanComplements.TotalResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted reciprocal sums with the dependence on the gap isolated -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
open FreeNumerator (Segment Logs phase)

def adjust (I : Finset ℕ) (B : ℝ) (F : ℕ → ℂ) (i : ℕ) :=
  if i ∈ I then F i/(B:ℂ) else 0

theorem adjust_unit (hb : 0 < B) (hf : ∀ i ∈ I, ‖F i‖ ≤ B) :
    ∀ i, ‖adjust I B F i‖ ≤ 1 := by
  intro i
  rw [adjust]
  split
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,div_le_one hb]
    exact hf _ ‹_›
  simp

theorem adjust_mul (hb : 0 < B) (F : ℕ → ℂ) (hi : i ∈ I) :
    B * adjust I B F i = F i := by
  rw [adjust,ite_eq_left hi]
  have : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

theorem Columns.weighted (hc : Columns C) [NeZero d] (hr : ColumnRange Y Q N d (a*e))
    (hK : 0 < K) (hA : 0 < A) (hf : ∀ q ∈ box Q, ‖F q‖ ≤ K)
    (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) (hz : ∀ q ∈ box Q, ¬found q d h e → F q = 0) :
    ‖∑ q ∈ box Q, ∑ n ∈ box N, F q * G n * mainTerm q (target a q) n (slot q d h e)‖ ≤
      K*A*(C * Y^(2-1/100:ℝ)) := by
  have he := hc hr (adjust_unit hK hf) (adjust_unit hA hg)
    (h := h) (fun q hq h₀ => by rw [adjust,ite_eq_left hq,hz q hq h₀,zero_div])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← abs_of_pos (mul_pos hK hA),← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,
    Complex.ofReal_mul,mul_sum]
  refine congrArg norm (sum_congr rfl fun q hq => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  conv_lhs => rw [← adjust_mul hK F hq,← adjust_mul hA G hn]
  ring

def gapTotal (a : ℤ) (N Q : ℝ) (G : ℕ → ℂ) (d : ℕ) (h e : ℤ) (J : Finset ℕ) :=
  total a Q fun q =>
    ∑ n ∈ box N, G n * (weight q d h e J * mainTerm q (target a q) n (slot q d h e))

theorem Columns.one_gap (hc : Columns C) [NeZero d] (hr : ColumnRange Y Q N d (a*e))
    (hA : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) (hJ : Segment M J) (h : ℤ) :
    gapTotal a N Q G d h e J ≤
      |(e:ℝ)|⁻¹*((d:ℝ)*A*(C * Y^(2-1/100:ℝ))) := by
  have hed : e ≠ 0 := (mul_ne_zero_iff.mp hr.nonzero).2
  have hd := NeZero.pos d
  unfold gapTotal
  obtain ⟨b,hb,he⟩ := total_polar a Q (fun q =>
    ∑ n ∈ box N, G n * (weight q d h e J * mainTerm q (target a q) n (slot q d h e)))
  let F q := b q * weight q d h e J
  have hF (q : ℕ) (hq : q ∈ box Q) : ‖F q‖ ≤ d*|(e:ℝ)|⁻¹ := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (weight_bound (in_box hq) hd hJ h e)
  have hz (q : ℕ) (_ : q ∈ box Q) (hh : ¬found q d h e) : F q = 0 := by
    unfold F weight
    rw [ite_eq_right hh,mul_zero]
  rw [he]
  refine le_trans (le_of_eq ?_) ((hc.weighted hr (by positivity) hA hF hg hz).trans_eq (by ring))
  refine congrArg norm (sum_congr rfl fun q _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by unfold F; ring

end Central

end
end
end Complements
