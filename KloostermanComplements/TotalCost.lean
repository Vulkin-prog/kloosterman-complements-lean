module

public import KloostermanComplements.WideRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum of the three errors with explicit slack -/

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

theorem Wide.price_le :
    Cover Y (price Y Q N (Y^overhead) (top M) (Y^overhead) (Y^overhead)) (2-79/10000:ℝ) := by
  have hp := H₀.xpos
  have hz := same hp overhead
  have ht := H₀.tcover
  have h₂ : Cover Y 2 overhead := ⟨by norm_num,H₀.two⟩
  have ha := (h₂.mul hz hp).mul ((ht.mul hz hp).mul
    (hz.mul (same hp (2-1/100:ℝ)) hp) hp) hp
  have hb := (h₂.mul H₀.qcover hp).mul ((h₂.mul H₀.ncover hp).mul
    (hz.mul ((((ht.mul hz hp).div H₀.qlower hp).mul hz hp).mul
      (ht.nat 2 hp) hp) hp) hp) hp
  exact (ha.plus hb H₀.hy H₀.two).weaken H₀.hy (by norm_num [max_def,skew,overhead,base])

theorem Wide.smooth_le :
    Cover Y (smoothCost Y M N Q (Y^overhead)) (2-1/1000:ℝ) := by
  have hp := H₀.xpos
  have hz := same hp overhead
  have hf : Cover Y 41 overhead := H₀.constant (by norm_num) (by norm_num)
  have hg : Cover Y 4 overhead := H₀.constant (by norm_num) (by norm_num)
  have hc := ((((((hf.mul hz hp).mul hz hp).mul (hg.mul (hz.nat 2 hp) hp) hp).mul
    (H₀.tcover.nat 2 hp) hp).mul H₀.hcover hp).mul H₀.price_le hp)
  exact hc.weaken H₀.hy (by norm_num [overhead,base])

theorem Wide.band_le :
    Cover Y (bandCost M N (Y^overhead)) (2-1/10000:ℝ) := by
  have hp := H₀.xpos
  have hz := same hp overhead
  have hf : Cover Y 8 overhead := H₀.constant (by norm_num) (by norm_num)
  have hc := (((hf.mul (hz.nat 9 hp) hp).mul H₀.mcover hp).mul
    H₀.ncover hp).div H₀.blower hp
  exact hc.weaken H₀.hy (by norm_num [skew,overhead,base])

theorem Wide.uniform_le :
    Cover Y (uniformCost M N (Y^overhead) accuracy (Y^(2-11*step))) (2-16*base) := by
  have hp := H₀.xpos
  have hz := same hp overhead
  have hf : Cover Y 4 overhead := H₀.constant (by norm_num) (by norm_num)
  have hm := H₀.mcover.real (by norm_num [accuracy,overhead,base] :
    (0:ℝ) ≤ 1+(accuracy-(1/600:ℝ)/2)) hp
  have ha := ((hz.nat 4 hp).mul hz hp).mul (same hp (2-11*step)) hp
  have hb := ((((hf.mul H₀.ncover hp).mul hz hp).mul hm hp).mul
    (hz.nat 2 hp) hp).mul (H₀.bcover.nat 2 hp) hp
  exact (ha.plus hb H₀.hy H₀.two).weaken H₀.hy
    (by norm_num [max_def,skew,step,accuracy,overhead,base])

theorem Wide.total :
    bill Y M N Q (Y^overhead) accuracy (Y^(2-11*step)) ≤ Y^(2-saving) := by
  have h₂ : Cover Y 2 overhead := ⟨by norm_num,H₀.two⟩
  have h := H₀.uniform_le.plus (H₀.smooth_le.plus H₀.band_le H₀.hy H₀.two) H₀.hy H₀.two
  exact ((h₂.mul h H₀.xpos).weaken H₀.hy (by norm_num [max_def,saving,overhead,base])).le

end Central

end
end
end Complements
