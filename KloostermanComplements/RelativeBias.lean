module

public import KloostermanComplements.LocalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoring the average with the true product scale MN -/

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

theorem combined_cost (hl : 2^20 ≤ log Y) (hA : A ≤ (A₀:ℝ)) :
    let t := 1/(logScale Y)^(A₀+1)
    t+t+t ≤ 1/(log Y)^A := by
  dsimp only
  have hh : 3 ≤ log Y := le_trans (by norm_num) hl
  have hp : 1 ≤ log Y := by linarith
  have hL := zero_lt_one.trans_le hp
  have hZ : 0 < logScale Y := by unfold logScale; positivity
  rw [← add_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hc : 1+1+(1:ℝ) ≤ log Y := by linarith
  refine (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hp hA)
    (by positivity) hL.le).trans ?_
  rw [Real.rpow_natCast,← pow_succ',logScale,← pow_mul]
  exact pow_le_pow_right₀ hp (by omega)

variable (H₀ : Wide Y M N Q)
include H₀

theorem Wide.ready (hY : 2 ≤ Y) (hl : 2^20 ≤ log Y)
    (hc : 1 ≤ C) (hC : C ≤ log Y) (hs : Short M U V)
    (hu : Mild C k U u) (hv : Mild C k V v) (hg : Mild C k N G) :
    Ready (Y^4) (logScale Y) C U V M N Q k u v G := by
  have he : 1 ≤ log Y := le_trans (by norm_num) hl
  have hz : C ≤ logScale Y := hC.trans (le_self_pow₀ he (by decide : (2:ℕ) ≠ 0))
  exact ⟨log_box hY hl,hc,hz,H₀.mone,H₀.none,H₀.qone,
    by linarith [H₀.mfourth,H₀.mpos],by linarith [H₀.nfourth,H₀.npos],
    by linarith [H₀.qfourth,H₀.qpos],hs,hu,hv,hg⟩

theorem Wide.recover (hh : Ready (Y^4) (logScale Y) C U V M N Q k u v G)
    (hl : 2^20 ≤ log Y) (hS : splitAt Y k B₀ A₀ ≤ Y^overhead)
    (h : OneBias U V N u v G B₀ (errorRate Y k B₀ A₀))
    (hf : triple a (bottom M) Q U V N u v G ≤ M*N*Y^(-base))
    (h₀ : Y^(-base) ≤ 1/(logScale Y)^(A₀+1)) (hA : A ≤ (A₀:ℝ)) :
    ordinary a Q U V N u v G ≤ M*N/(log Y)^A := by
  have hp := H₀.xpos
  have hm := H₀.mpos
  have hn := H₀.npos
  obtain ⟨hd,hD,_⟩ := levels H₀.mone
  have hD' : bottom M ≤ 2*Y^4 := by
    have hu : bottom M ≤ Y^4 := power_four (H₀.bcover.weaken H₀.hy (by norm_num))
    linarith
  have hw := split_ge hl k B₀ A₀
  have hs : splitAt Y k B₀ A₀ ≤ bottom M :=
    hS.trans ((Real.rpow_le_rpow_of_exponent_le H₀.hy
      (by norm_num [overhead,base] : overhead ≤ (1/6100:ℝ))).trans H₀.blower)
  have he : 0 ≤ errorRate Y k B₀ A₀ := by unfold errorRate; positivity
  have hb : bottom M*splitAt Y k B₀ A₀ ≤ top M*bottom M :=
    mul_le_mul hD hs (by linarith) (by linarith)
  refine (hh.restore he hw h hd hD' hs (hb.trans H₀.room.1) (hb.trans H₀.room.2) a).trans ?_
  rw [split_cost hl,split_low hl]
  refine (add_le_add (add_le_add (hf.trans (mul_le_mul_of_nonneg_left h₀
    (by positivity))) (le_refl _)) (le_refl _)).trans ?_
  rw [← mul_add,← mul_add,div_eq_mul_one_div (M*N)]
  exact mul_le_mul_of_nonneg_left (combined_cost hl hA) (by positivity)

end Central

end
end
end Complements
