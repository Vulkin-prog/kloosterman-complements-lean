module

public import KloostermanComplements.CentralScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sizes in an independent three-dimensional box -/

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
variable {t s x y z τ ρ ν : ℝ}


structure Wide (Y M N Q : ℝ) : Prop where
  hy : 1 ≤ Y
  big : 2^20 ≤ Y^overhead
  m : inRange Y skew M
  n : inRange Y skew N
  q : inRange Y skew Q

theorem inRange_four (h₁ : 1 ≤ Y) (h₂ : 2^20 ≤ Y^overhead) (h : inRange Y skew x) :
    4 ≤ x := by
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^20) (h₂.trans ((Real.rpow_le_rpow_of_exponent_le
    h₁ (by norm_num [overhead,skew,base] : overhead ≤ 1-skew)).trans h.1))

variable (H₀ : Wide Y M N Q)
include H₀

theorem Wide.xpos : 0 < Y := zero_lt_one.trans_le H₀.hy

theorem Wide.constant {x : ℝ} (h : 0 ≤ x) (hb : x ≤ 2^20) :
    Cover Y x overhead := ⟨h,hb.trans H₀.big⟩

theorem Wide.two : 2 ≤ Y^overhead := le_trans (by norm_num : (2:ℝ) ≤ 2^20) H₀.big

theorem Wide.mfour : 4 ≤ M := inRange_four H₀.hy H₀.big H₀.m
theorem Wide.mone : 1 ≤ M := le_trans (by norm_num : (1:ℝ) ≤ 4) H₀.mfour
theorem Wide.mpos : 0 < M := zero_lt_one.trans_le H₀.mone
theorem Wide.mcover : Cover Y M (1+skew) := ⟨H₀.mpos.le,H₀.m.2⟩

theorem Wide.nfour : 4 ≤ N := inRange_four H₀.hy H₀.big H₀.n
theorem Wide.none : 1 ≤ N := le_trans (by norm_num : (1:ℝ) ≤ 4) H₀.nfour
theorem Wide.npos : 0 < N := zero_lt_one.trans_le H₀.none
theorem Wide.ncover : Cover Y N (1+skew) := ⟨H₀.npos.le,H₀.n.2⟩

theorem Wide.qfour : 4 ≤ Q := inRange_four H₀.hy H₀.big H₀.q
theorem Wide.qone : 1 ≤ Q := le_trans (by norm_num : (1:ℝ) ≤ 4) H₀.qfour
theorem Wide.qpos : 0 < Q := zero_lt_one.trans_le H₀.qone
theorem Wide.qcover : Cover Y Q (1+skew) := ⟨H₀.qpos.le,H₀.q.2⟩

theorem Wide.tcover : Cover Y (top M) (1/590:ℝ) :=
  (H₀.mcover.real (by norm_num : (0:ℝ) ≤ 1/600) H₀.xpos).weaken H₀.hy (by norm_num [skew,base])

theorem Wide.hcover : Cover Y (Model.height M) (1/295:ℝ) :=
  (H₀.mcover.real (by norm_num : (0:ℝ) ≤ 1/300) H₀.xpos).weaken H₀.hy (by norm_num [skew,base])

theorem Wide.bcover : Cover Y (bottom M) (1/5900:ℝ) :=
  (H₀.mcover.real (by norm_num : (0:ℝ) ≤ 1/6000) H₀.xpos).weaken H₀.hy (by norm_num [skew,base])

theorem Wide.blower : Y^(1/6100:ℝ) ≤ bottom M :=
  (Real.rpow_le_rpow_of_exponent_le H₀.hy
    (by norm_num [skew,base] : (1/6100:ℝ) ≤ (1-skew)*(1/6000))).trans
      (below_power H₀.m.1 (by norm_num) H₀.xpos)

theorem Wide.qlower : Y^(49/100:ℝ) ≤ √Q := by
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_le H₀.hy
    (by norm_num [skew,base] : (49/100:ℝ) ≤ (1-skew)*(1/2))).trans
      (below_power H₀.q.1 (by norm_num) H₀.xpos)

end Central

end
end
end Complements
