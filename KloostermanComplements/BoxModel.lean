module

public import KloostermanComplements.BoxDiscard
public import KloostermanComplements.BoxComparison

/-! # The intermediate weights in Lemma B.1 -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

/-- Estimate with the intermediate (one large-divisor sum) weight on every
side. There is no upper restriction on a single scale in this argument. -/
theorem middle_bound (a : ℤ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {Q : ℝ},
      Box x P T Z → 1 ≤ Q → 2*Q ≤ x ^ ((501:ℝ)/1000) →
      total a (moduli a Q) P.set T.set Z.set (middle x) (middle x) (middle x) ≤
        C * x / (log x)^A := by
  obtain ⟨C,hC,h⟩ := comparison_proved
  have he : 0 ≤ costExp A := by unfold costExp; positivity
  refine ⟨3+C*17,by positivity,?_⟩
  filter_upwards [discard a hA,h.model_log hC.le A,brun_approx he,
    sieve_bounds,eventually_ge_atTop (1:ℝ)] with x hd hu hb hs hx P T Z Q ht hq hQ
  obtain ⟨β,hβ,hβ'⟩ := hb
  have hy : (⌊bpY x⌋₊:ℝ) ≤ bpY x :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) _)
  have hy' := hy.trans hs.2.2.2
  have hmid : Controlled x (middle x) :=
    control_lift (initial_bound _) (coeff_bound x) hx hy'
  let u := model ⌊bpY x⌋₊ (coeff x) β
  have hm : Controlled x u := control_model (coeff_bound x) hβ hx hy'
  have hg : Gap x (costExp A) (u - middle x) :=
    gap_lift (initial_bound _) (coeff_bound x) hβ hx hy' hβ'
  have hd₁ := hd ht hq hQ hg hmid hmid
  have hd₂ := hd ht.rotate hq hQ hg hmid hm
  have hd₃ := hd ht.rotate.rotate hq hQ hg hm hm
  have hsub : moduli a Q ⊆ FixedPrime.classes a (x ^ ((501:ℝ)/1000)) := by
    intro q hq'
    obtain ⟨hq',hqa⟩ := mem_filter.mp hq'
    obtain ⟨hql,hqu⟩ := mem_Ioc.mp hq'
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hql),
        hqu.trans (Nat.floor_mono hQ)⟩,hqa⟩
  have hv : total a (moduli a Q) P.set T.set Z.set u u u ≤ C*17*x/(log x)^A :=
    hu hsub (ht.hi_bound (zero_le_one.trans hx)) hy (coeff_bound x) hβ
  refine (replace_three (f':=u) (g':=u) (h':=u)).trans
    ((add_le_add (add_le_add (add_le_add hd₁ hd₂) hd₃) hv).trans_eq ?_)
  ring

end
end Complements.RoughBox
