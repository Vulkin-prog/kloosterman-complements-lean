module

public import KloostermanComplements.ReadDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sample the transform on an interval of natural representatives -/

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
variable {P : ℕ} {f₀ : ZMod P → ℂ}

open Sampling.Arc (count)

theorem interval_read [NeZero P] (hl : k < P) (j : ℕ) (f : ZMod P → ℂ) (ξ : ℝ) :
    (∑ m ∈ Ioc j k, sampled f m * phase (-ξ*m)) =
      circle (fun x => count ((j+1:ℕ):ZMod P) (k-j) x * f x) ξ := by
  rw [circle]
  simp only [count,sum_mul]
  rw [sum_comm]
  symm
  trans ∑ r ∈ range (k-j), sampled f (j+1+r) * phase (-ξ*(j+1+r:ℕ))
  · refine sum_congr rfl fun r hr => ?_
    have he := mem_range.mp hr
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,← Nat.cast_add,sampled,
      ZMod.val_cast_of_lt (by omega : j+1+r < P)]
    rfl
  refine sum_nbij' (fun r : ℕ => j+1+r) (fun m => m-(j+1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro i hi; simp only [mem_range,mem_Ioc] at *;omega

theorem dyad_fourier [NeZero P] (hp : 2*U < P) (hf : FourierBounds f₀ M ε) (ξ : ℝ) :
    ‖∑ m ∈ box U, sampled f₀ m * phase (-ξ*m)‖ ≤ M^(1+(ε-(1/600:ℝ)/2)) := by
  have he : ⌊2*U⌋₊ < P := by
    by_cases h : 0 ≤ 2*U
    · exact (Nat.floor_lt h).mpr hp
    rw [Nat.floor_of_nonpos (not_le.mp h).le]
    exact NeZero.pos _
  rw [box,interval_read he]
  exact hf.2.1 _ _ (by omega) _

theorem error_projection [Fact P.Prime] (hq : 0 < Q) (hn : 0 < N) (hm : 0 < M)
    (ht : ∀ q ∈ box Q, tau q ≤ Z) (hz : 1 ≤ Z) (hw : 1 ≤ W)
    (ha : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A)
    (hU : 0 < U) (hp : 10*U < P) (hp' : (P:ℝ) < 20000*U)
    (hb : 1 ≤ B) (hf : ∀ i, ‖f₀ i‖ ≤ B) (hu : gowersNorm 3 f₀ ≤ T)
    (hF : FourierBounds f₀ M ε) (hr : RawCriterion U N Q T L a) :
    discrepancy a W Q (box N) (box U) (sampled f₀) G ≤
      B*A*L + 4*N*A*M^(1+(ε-(1/600:ℝ)/2))*Z^2*W^2 := by
  exact (projected_total hq hn (zero_le_one.trans hz) ht hw ha.le hg (by positivity)
    (dyad_fourier (by linarith : 2*U < P) hF) a).trans
    (add_le_add (hr.bound hU hn hq hp hp' hb hf hu ha hg) (le_refl _))

end Central

end
end
end Complements
