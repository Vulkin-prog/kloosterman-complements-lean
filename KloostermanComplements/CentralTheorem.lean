module

public import KloostermanComplements.IndependentBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 11.1 with the published and widened periodic ranges -/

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


def Centered (C Y x : ℝ) :=
  Y^(1-12*base/5) ≤ C*x ∧ x ≤ C*Y^(1+12*base/5)

def Mild (C : ℝ) (k : ℕ) (U : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ i ∈ box U, ‖u i‖ ≤ C*tau i^k

theorem Centered.widen (h : Centered C Y x) (hC : 1 ≤ C) (hy : 1 ≤ Y)
    (hc : C ≤ Y^overhead) : inRange Y skew x := by
  have hp := zero_lt_one.trans_le hy
  have hcx := lt_of_lt_of_le (by positivity) h.1
  have hx := pos_of_mul_pos_right hcx (zero_le_one.trans hC)
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < Y^overhead)
    rw [← Real.rpow_add hp]
    exact (Real.rpow_le_rpow_of_exponent_le hy
      (by norm_num [skew,base,overhead] : overhead+(1-skew) ≤ 1-12*base/5)).trans
        (h.1.trans (mul_le_mul_of_nonneg_right hc hx.le))
  · have hh : Cover Y C overhead := ⟨zero_le_one.trans hC,hc⟩
    exact h.2.trans ((hh.mul (same hp (1+12*base/5)) hp).weaken hy
      (by norm_num [overhead,skew,base])).le

theorem Mild.point (hu : Mild C k U u) (hc : 1 ≤ C) (hp : 0 ≤ U) (hU : 2*U ≤ Y^4)
    (h : C*Sampling.overhead Y^k ≤ Y^inputRate) : Point U (Y^inputRate) u := by
  intro i hi
  have he := Sampling.tau_le (((inside hp).mp hi).2.trans hU)
  exact (hu i hi).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) he k) (zero_le_one.trans hc)).trans h)

theorem relative (hy : 1 ≤ Y) (hm : inRange Y skew M) (hn : inRange Y skew N) :
    Y^(2-saving) ≤ M*N*Y^(-base) := by
  have hp := zero_lt_one.trans_le hy
  rw [show 2-saving = (1-skew)+(1-skew)+(-base) by norm_num [skew,base,saving],
    Real.rpow_add hp,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hm.1 hn.1 (by positivity)
    (le_trans (by positivity) hm.1)) (by positivity)

/-- Theorem 11.1, with separate bounds in terms of Y² and of the true volume MN.
A fixed nonzero residue satisfies the growing bound eventually. -/
theorem theorem_11_1_stronger (hC : 1 ≤ C) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      a ≠ 0 → |(a:ℝ)| ≤ Y^step → inRange Y skew M → inRange Y skew N →
      inRange Y skew Q → Short M U V → Mild C k U u → Mild C k V v → Mild C k N G →
      triple a (bottom M) Q U V N u v G ≤ Y^(2-saving) ∧
      triple a (bottom M) Q U V N u v G ≤ M*N*Y^(-base) := by
  filter_upwards [independent,base_case,Sampling.absorb C k inputRate_pos]
    with Y hh hc h a M N Q U V u v G ha hb hm hn hq hs hu hv hg
  have H₀ : Wide Y M N Q := ⟨hc.hy,hc.logs.big,hm,hn,hq⟩
  obtain ⟨hU,hV,hU',hV'⟩ := hs.large H₀.mone
  have hr := H₀.mfourth
  have h₀ := hh ha hb hm hn hq hs
    (hu.point hC (zero_le_one.trans hU) (by linarith) h)
    (hv.point hC (zero_le_one.trans hV) (by linarith) h)
    (hg.point hC H₀.npos.le H₀.nfourth h)
  exact ⟨h₀,h₀.trans (relative hc.hy hm hn)⟩

theorem theorem_11_1 (ha : a ≠ 0) (hC : 1 ≤ C) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      Centered C Y M → Centered C Y N → Centered C Y Q → Short M U V →
      Mild C k U u → Mild C k V v → Mild C k N G →
      triple a (bottom M) Q U V N u v G ≤ Y^(2-base) := by
  filter_upwards [theorem_11_1_stronger hC k,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop step_pos).eventually (eventually_ge_atTop |(a:ℝ)|),
    (tendsto_rpow_atTop overhead_pos).eventually (eventually_ge_atTop C)]
    with Y hh hy hb hc M N Q U V u v G hm hn hq hs hu hv hg
  exact (hh ha hb (hm.widen hC hy hc) (hn.widen hC hy hc)
    (hq.widen hC hy hc) hs hu hv hg).1.trans
      (Real.rpow_le_rpow_of_exponent_le hy (by norm_num [saving,base]))

end Central

end
end
end Complements
