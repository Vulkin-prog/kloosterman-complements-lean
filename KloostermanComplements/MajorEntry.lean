module

public import KloostermanComplements.ColumnWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the nonzero modes absolutely over the moduli -/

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

structure Range (Y X Z Q N W : ℝ) (a : ℤ) : Prop where
  logs : Logs X Z
  powers : 1 ≤ Y
  qpos : 0 < Q
  npos : 0 < N
  wpos : 1 ≤ W
  small : W*Q ≤ X
  divisor : ∀ q ∈ box Q, tau q ≤ Z
  columns : ∀ d : ℕ, (d:ℝ) ≤ W → ∀ e ∈ window X, ColumnRange Y Q N d (a*e)

def firstPrice (Y Z W A C : ℝ) := 2*Z * (W*A*(C * Y^(2-1/100:ℝ)))

def secondPrice (Q N Z W A : ℝ) := 2*Q*(2*N*(A*((W*Z/√Q)*Z*W^2)))

def price (Y Q N Z W A C : ℝ) := firstPrice Y Z W A C + secondPrice Q N Z W A

def majorEntry (a : ℤ) (N : ℝ) (J : Finset ℕ) (d : ℕ) (h : ℤ) (G : ℕ → ℂ) (q : ℕ) :=
  ∑ n ∈ box N, G n * major q d h J (target a q) n

variable (H₀ : Range Y X Z Q N W a)
include H₀

theorem Range.fits (hd : (d:ℝ) ≤ W) (hq : q ∈ box Q) : (d:ℝ)*q/2 ≤ X := by
  have he := ((inside H₀.qpos.le).mp hq).2
  have := H₀.wpos
  nlinarith [mul_le_mul hd he (by positivity) (show 0 ≤ W by positivity),H₀.small]

theorem Range.major (hc : Columns C) (hC : 0 < C) (hd : 0 < d) (hw : (d:ℝ) ≤ W)
    (hA : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) (hJ : Segment M J) (h : ℤ) :
    total a Q (majorEntry a N J d h G) ≤ firstPrice Y Z W A C := by
  have : NeZero d := ⟨hd.ne'⟩
  let V (e : ℤ) (q : ℕ) := ∑ n ∈ box N,
    G n * (weight q d h e J * mainTerm q (target a q) n (slot q d h e))
  have he : total a Q (majorEntry a N J d h G) =
      total a Q (fun q => ∑ e ∈ window X, V e q) := by
    refine sum_congr rfl fun q hq => congrArg norm ?_
    have hq' := to_box hq
    unfold majorEntry V
    simp_rw [major_window (in_box hq') hd (H₀.fits hw hq'),mul_sum]
    rw [sum_comm]
  rw [he]
  refine (total_sum ..).trans ?_
  have := H₀.powers
  have := H₀.wpos
  calc
    _ ≤ ∑ e ∈ window X, |(e:ℝ)|⁻¹*(W*A*(C * Y^(2-1/100:ℝ))) := by
      refine sum_le_sum fun e he => (hc.one_gap (H₀.columns d hw e he) hA hg hJ h).trans ?_
      gcongr
    _ ≤ _ := by
      rw [← sum_mul,firstPrice]
      exact mul_le_mul_of_nonneg_right (window_sum H₀.logs) (by positivity)

theorem Range.projected_error (hd : 0 < d) (hw : (d:ℝ) ≤ W)
    (hA : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) (hJ : Segment M J) (h : ℤ) :
    total a Q (fun q =>
      entry a W (box N) J (modulation d h) G q - majorEntry a N J d h G q) ≤
      secondPrice Q N Z W A := by
  have hn := H₀.npos
  have hz := H₀.logs.pos
  have hq := H₀.qpos
  have hW := H₀.wpos
  refine total_le a hq.le (by positivity) ?_
  intro q hq'
  have hu := to_box hq'
  have : NeZero q := ⟨(in_box hu).ne'⟩
  have ht := H₀.divisor q hu
  have h₀ := ((inside hq.le).mp hu).1
  have := tau_one q
  rw [entry,majorEntry,← sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ box N, A*((W*Z/√Q)*Z*W^2) := by
      refine norm_sum_le_of_le _ fun n hn' => ?_
      rw [← mul_sub,norm_mul]
      refine mul_le_mul (hg n hn') ((twist_major (target_unit (mem_filter.mp hq').2)
        H₀.logs hd (H₀.fits hw hu) hw h hJ n).trans ?_) (norm_nonneg _) hA.le
      gcongr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_len hn.le) (by positivity)

theorem Range.rational_phase (hc : Columns C) (hC : 0 < C) (hd : 0 < d) (hw : (d:ℝ) ≤ W)
    (hA : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) (hJ : Segment M J) (h : ℤ) :
    discrepancy a W Q (box N) J (modulation d h) G ≤ price Y Q N Z W A C :=
  (total_diff a Q _ (majorEntry a N J d h G)).trans
    (add_le_add (H₀.major hc hC hd hw hA hg hJ h)
      (H₀.projected_error hd hw hA hg hJ h))

end Central

end
end
end Complements
