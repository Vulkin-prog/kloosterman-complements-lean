module

public import KloostermanComplements.WideGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform preparation of the two convolution dyads -/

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


variable (H₀ : Wide Y M N Q)
include H₀

theorem Wide.qfourth : 2*Q ≤ Y^4 := by
  have hc : Cover Y 2 overhead := ⟨by norm_num,H₀.two⟩
  exact power_four ((hc.mul H₀.qcover H₀.xpos).weaken H₀.hy (by norm_num [overhead,skew,base]))

theorem Wide.mfourth : 8000*M ≤ Y^4 := by
  have hc : Cover Y 8000 overhead := H₀.constant (by norm_num) (by norm_num)
  exact power_four ((hc.mul H₀.mcover H₀.xpos).weaken H₀.hy (by norm_num [overhead,skew,base]))

theorem Wide.nfourth : 2*N ≤ Y^4 := by
  have hc : Cover Y 2 overhead := ⟨by norm_num,H₀.two⟩
  exact power_four ((hc.mul H₀.ncover H₀.xpos).weaken H₀.hy (by norm_num [overhead,skew,base]))

theorem Wide.input : Y^inputRate ≤ M^(accuracy/8) := by
  exact (Real.rpow_le_rpow_of_exponent_le H₀.hy
    (by norm_num [inputRate,accuracy,overhead,skew,base] :
      inputRate ≤ (1-skew)*(accuracy/8))).trans
        (below_power H₀.m.1 (by norm_num [accuracy,overhead,base]) H₀.xpos)

theorem Wide.at_scale : Y^overhead ≤ M :=
  (Real.rpow_le_rpow_of_exponent_le H₀.hy
    (by norm_num [skew,overhead,base] : overhead ≤ 1-skew)).trans H₀.m.1

theorem Wide.prepared (hc : BaseCase Y) (ha : a ≠ 0) (hb : |(a:ℝ)| ≤ Y^step) :
    Prepared a Y (auxLength Y) M N Q (Y^overhead) accuracy (Y^(2-11*step)) := by
  obtain ⟨hl,hu,_⟩ := levels H₀.mone
  have h₀ : top M*Q ≤ auxLength Y :=
    ((H₀.tcover.mul H₀.qcover H₀.xpos).weaken H₀.hy (by norm_num [skew,base])).le
  have hq : ∀ q ∈ box Q, tau q ≤ Y^overhead := fun q hq =>
    hc.div q (((inside H₀.qpos.le).mp hq).2.trans H₀.qfourth)
  refine ⟨⟨hc.logs,H₀.hy,H₀.qpos,H₀.npos,hl.trans hu,h₀,hq,
    fun _ hd _ he => H₀.frequency ha hb hd he⟩,H₀.mfour,H₀.none,H₀.qsize,H₀.cutoff,
    H₀.room,hc.cols,fun i hi => hc.div i (hi.trans H₀.mfourth),?_,H₀.raw hc.raw ha hb⟩
  exact ((H₀.mcover.real accuracy_pos.le H₀.xpos).weaken H₀.hy
    (by norm_num [accuracy,overhead,skew,base])).le

end Central

end
end
end Complements
