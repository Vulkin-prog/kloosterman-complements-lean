module

public import KloostermanComplements.ModelTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform Fourier control pays for the small projection of the error term -/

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

def countEntry (a : ℤ) (I J : Finset ℕ) (F G : ℕ → ℂ) (q : ℕ) :=
  ∑ n ∈ I, G n * ∑ m ∈ J.filter (fun m : ℕ => (q:ℤ) ∣ (m:ℤ)*n-a), F m

def countTotal (a : ℤ) (Q : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ) :=
  total a Q (countEntry a I J F G)

theorem target_congruence [NeZero q] (a : ℤ) (m n : ℕ) :
    ((m*n:ℕ):ZMod q) = target a q ↔ (q:ℤ) ∣ (m:ℤ)*n-a := by
  rw [target_coe,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,sub_eq_zero]

theorem entry_count [NeZero q] (a : ℤ) (W : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ) :
    entry a W I J F G q = countEntry a I J F G q -
      ∑ n ∈ I, G n * ∑ m ∈ J, F m * inner W q (target a q) m n := by
  simp only [entry,countEntry,chiDelta,target_congruence,inner,sum_filter,
    mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]

theorem projected_total (hq : 0 < Q) (hn : 0 < N) (_hz : 0 ≤ Z)
    (ht : ∀ q ∈ box Q, tau q ≤ Z) (hw : 1 ≤ W)
    (hA : 0 ≤ A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A)
    (hL : 0 ≤ L) (hf : ∀ ξ : ℝ, ‖∑ m ∈ J, F m * phase (-ξ*m)‖ ≤ L) (a : ℤ) :
    discrepancy a W Q (box N) J F G ≤ countTotal a Q (box N) J F G +
      4*N*A*L*Z^2*W^2 := by
  refine (total_diff a Q _ (countEntry a (box N) J F G)).trans
    (add_le_add (le_refl _) ?_)
  rw [show 4*N*A*L*Z^2*W^2 = 2*Q*(2*N*(A*((L/Q)*Z^2*W^2))) by field_simp;ring]
  refine total_le a hq.le (by positivity) ?_
  intro q hq'
  have hu := to_box hq'
  have : NeZero q := ⟨(in_box hu).ne'⟩
  have ht' := ht q hu
  have hp := ((inside hq.le).mp hu).1
  have := tau_one q
  rw [entry_count,sub_right_comm,sub_self,zero_sub,norm_neg]
  calc
    _ ≤ ∑ _ ∈ box N, A*((L/Q)*Z^2*W^2) := by
      refine norm_sum_le_of_le _ fun n hn' => ?_
      rw [norm_mul]
      refine mul_le_mul (hg n hn') ((inner_bound hw _ _ hL hf).trans ?_)
        (norm_nonneg _) hA
      gcongr
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_len hn.le) (by positivity)

end Central

end
end
end Complements
