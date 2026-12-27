module

public import KloostermanComplements.OneBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing short characters against a divisor moment on the moduli -/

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

def leakage (k B : ℕ) := 10 + 2*toll k + toll B

theorem low_fee (hz : 1 ≤ Z) (k B : ℕ) :
    Z^2 * (Z^(toll k))^2 * Z^(toll B) ≤ Z^(leakage k B) := by
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ hz (by unfold leakage;omega)

theorem medium_fee (hz : 2^20 ≤ Z) (k B : ℕ) :
    6*Z^7*Z^(toll k) ≤ Z^(leakage k B) := by
  have hp : 1 ≤ Z := le_trans (by norm_num) hz
  have hh : 6 ≤ Z^1 := by rw [pow_one];exact le_trans (by norm_num) hz
  have := zero_lt_one.trans_le hp
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ Z^7)) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ hp (by unfold leakage;omega)

variable (H₀ : Ready X Z C U V M N Q k u v G)
include H₀

theorem Ready.low_point (he : 0 ≤ E) (hw : 0 ≤ W) (h : OneBias U V N u v G B₀ E)
    (a : ℤ) (hq : q ∈ box Q) :
    ‖bandEntry a (FreeNumerator.Conduct.window 1 W) (box N) (sourceBand M)
      (productSeq U V u v) G q‖ ≤
      Z^2/Q * (W^2 * (W*M*N*(Z^(toll k))^2*E)) * tau q^B₀ := by
  have : NeZero q := ⟨(in_box hq).ne'⟩
  have hm := H₀.mpos
  have hn := H₀.npos
  have hQ := H₀.qpos
  have hz := H₀.zpos
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  refine (band_point H₀.scale.logs hQ H₀.hq hq ..).trans ?_
  rw [mul_assoc (Z^2/Q),mul_assoc (W^2)]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum
    (fun χ hχ => H₀.twists he h hχ)).trans ?_) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (low_count hw) (by positivity)

theorem Ready.low_total (he : 0 ≤ E) (hw : 0 ≤ W) (h : OneBias U V N u v G B₀ E) (a : ℤ) :
    total a Q (bandEntry a (FreeNumerator.Conduct.window 1 W) (box N) (sourceBand M)
      (productSeq U V u v) G) ≤ M*N*(Z^(leakage k B₀)*W^3*E) := by
  have hm := H₀.mpos
  have hn := H₀.npos
  have hQ := H₀.qpos
  have hz := H₀.zpos
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show moduli a Q ⊆ box Q from filter_subset ..)
    (fun _ _ _ => norm_nonneg _)) ?_
  refine (sum_le_sum (fun q hq => H₀.low_point he hw h a hq)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (H₀.scale.tau_sum hQ.le H₀.hq B₀) (by positivity)).trans ?_
  refine le_trans (b := M*N*((Z^2 * (Z^(toll k))^2 * Z^(toll B₀))*W^3*E)) ?_ ?_
  · exact le_of_eq (by field_simp)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (low_fee H₀.scale.logs.one k B₀)
        (by positivity)) he) (by positivity)

end Central

end
end
end Complements
