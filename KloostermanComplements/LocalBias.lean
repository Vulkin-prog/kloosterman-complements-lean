module

public import KloostermanComplements.CentralTheorem
public import BilinearSampling.SmallTwists
public import FreeNumerator.WeightData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From interval discrepancy to induced characters of small conductor -/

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

open FreeNumerator.Conduct (twistI chare chare_nn fixed_band in_window)
open DirichletCharacter
variable {s : Finset ℕ} {χ : DC q} {ψ : DC d}
    {E L₀ D₁ R₁ x y t : ℝ} {K₀ B₀ A₀ v₀ j₀ : ℕ}

/-- Local Siegel–Walfisz input at one prescribed accuracy.
The additional coprimality condition is independent of the modulus. -/
def Bias (U : ℝ) (B : ℕ) (E : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ I : Finset ℕ, Segment U I → ∀ r : ℕ, 0 < r → ∀ d : ℕ, 0 < d → ∀ c : ℕ,
    c.Coprime d → ‖∑ i ∈ I with i.Coprime r, u i * FreeNumerator.delta d c i‖ ≤ U * tau r^B * E

theorem Bias.mono (hu : Bias U B₀ E u) (hp : 0 ≤ U) (he : E ≤ L) :
    Bias U B₀ L u := by
  intro I hI r hr d hd c hc
  exact (hu I hI r hr d hd c hc).trans
    (mul_le_mul_of_nonneg_left he (by unfold tau; positivity))

theorem nonprincipal_delta [NeZero d] (hψ : ψ ≠ 1) (i : ℕ) :
    ψ i = ∑ z : ZMod d, ψ z * FreeNumerator.delta d z.val i := by
  simp only [FreeNumerator.delta,ZMod.natCast_zmod_val,mul_sub,sum_sub_distrib,
    ← sum_mul,MulChar.sum_eq_zero_of_ne_one hψ,zero_mul,sub_zero]
  simp [mul_ite]

theorem Bias.twist [NeZero q] (hu : Bias U B₀ E u) (hp : 0 ≤ U) (he : 0 ≤ E)
    (hχ : 1 < (χ.conductor:ℝ)) (hd : (χ.conductor:ℝ) ≤ W) :
    ‖twistI u (box U) χ‖ ≤ W*(U*tau q^B₀*E) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn := Sampling.Reduction.primitive_nonprincipal χ hχ
  have h₀ : twistI u (box U) χ =
      ∑ i ∈ box U with i.Coprime q, u i * χ.primitiveCharacter i := by
    rw [twistI,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Sampling.induced_value]
    split <;> simp
  have hg : 0 ≤ U*tau q^B₀*E := by unfold tau; positivity
  rw [h₀]
  conv_lhs => enter [1,2,i,2]; rw [nonprincipal_delta hn]
  simp only [mul_sum]
  rw [sum_comm]
  refine (norm_sum_le_of_le _ (fun z _ => show
    ‖∑ i ∈ box U with i.Coprime q, u i * (χ.primitiveCharacter z * FreeNumerator.delta χ.conductor z.val i)‖ ≤
      U*tau q^B₀*E from ?_)).trans ?_
  · by_cases hz : IsUnit z
    · have hcop := (ZMod.isUnit_iff_coprime z.val χ.conductor).mp (by simpa using hz)
      simp_rw [mul_left_comm (u _) (χ.primitiveCharacter z),← mul_sum,norm_mul]
      exact (mul_le_mul (χ.primitiveCharacter.norm_le_one _) (hu _ (Segment.all U)
        q (NeZero.pos _) _ (NeZero.pos _) _ hcop) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [χ.primitiveCharacter.map_nonunit hz,zero_mul,mul_zero,
        sum_const_zero,norm_zero] using hg
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd hg

end Central

end
end
end Complements
