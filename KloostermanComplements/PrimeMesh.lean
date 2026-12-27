module

public import KloostermanComplements.PrimeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The loss in exponent in passing to maximal errors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FixedPrime
open Filter
open scoped ArithmeticFunction BigOperators

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

/-- Any positive gap between the two distribution exponents suffices. -/
theorem first_point (hx : 1 ≤ X) (hd : 1 ≤ D)
    (hu : D ≤ X^(b-e)) (hv : D ≤ X^((1:ℝ)/2)) (hb : b ≤ 1) (hb' : 0 ≤ b)
    (hy : X/D ≤ y) : X^e ≤ y^b ∧ X^((1:ℝ)/2) ≤ y ∧ log X ≤ 2*log y := by
  have hp := zero_lt_one.trans_le hx
  have hD := zero_lt_one.trans_le hd
  have hh : X^((1:ℝ)/2) ≤ y := by
    refine le_trans ((le_div_iff₀ hD).mpr ?_) hy
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]; norm_num
  have hlog := log_le_log (by positivity) hh
  rw [Real.log_rpow hp] at hlog
  refine ⟨le_trans ?_ (Real.rpow_le_rpow (by positivity) hy hb'),hh,by linarith⟩
  rw [Real.div_rpow hp.le hD.le,le_div_iff₀ (by positivity)]
  have he := (Real.rpow_le_rpow_of_exponent_le hd hb).trans_eq (Real.rpow_one D)
  refine (mul_le_mul_of_nonneg_left (he.trans hu) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp,add_sub_cancel]

theorem point_price (hA : 0 ≤ A) (hc : 0 ≤ C) (hx : 0 < log X)
    (hy0 : 0 < y) (hy : y ≤ X) (hu : log X ≤ 2*log y) :
    C*y/(log y)^A ≤ (C*2^A)*X/(log X)^A := by
  have hyl : 0 < log y := by linarith
  have hl := Real.rpow_le_rpow hx.le hu hA
  rw [Real.mul_rpow (by norm_num) hyl.le] at hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hy hc) hl (by positivity)
    (mul_nonneg hc (hy0.le.trans hy))).trans_eq ?_
  ring

theorem charge_bound (h : FixedEnd a b (error F)) (hb : 0 < b) (hu : b ≤ 1)
    (he : e < b) (he0 : 0 ≤ e) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ classes a (X^e), charge F X ((log X)^B) q ≤ C*X/(log X)^A := by
  have hab := add_pos_of_pos_of_nonneg hA hB
  obtain ⟨c,hc,h⟩ := h (A+B) hab
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨2*(c*2^(A+B)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    log_cost B (sub_pos.mpr he), log_cost B (by norm_num : (0:ℝ) < 1/2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop T)]
    with X hx hl hd1 hd2 ht
  have hp := zero_lt_one.trans_le hx
  have hlp := zero_lt_one.trans_le hl
  let D := (log X)^B
  have hd : 1 ≤ D := Real.one_le_rpow hl hB
  unfold charge
  rw [sum_comm]
  have hi : ∀ i ∈ grid D, ∑ q ∈ classes a (X^e), |error F (point X D i) q| ≤
      (c*2^(A+B))*X/(log X)^(A+B) := by
    intro i hi
    obtain ⟨hq,hy,hlog⟩ :=
      first_point hx hd hd1 hd2 hu hb.le (point_lower hp.le hd hi)
    exact (hT _ (ht.trans hy) _ (Real.one_le_rpow hx he0) hq).trans
      (point_price hab.le hc.le hlp ((Real.rpow_pos_of_pos hp _).trans_le hy) (point_upper ..) hlog)
  refine (sum_le_sum hi).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (grid_card hd) (by positivity)).trans_eq ?_
  dsimp [D]
  rw [Real.rpow_add hlp]
  field_simp

/-- A nonnegative majorant independent of the endpoint. -/
def Uniform (a : ℤ) (e : ℝ) (G : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∃ V : ℕ → ℝ, (∀ q ∈ classes a (X^e), 0 ≤ V q ∧
      ∀ y ∈ Set.Icc 2 X, |G y q| ≤ V q) ∧
    ∑ q ∈ classes a (X^e), V q ≤ C*X/(log X)^A

theorem FixedEnd.uniform (h : FixedEnd a b (error F))
    (hf : ∀ q, Monotone (fun y => F y q)) (h0 : ∀ q, F 0 q = 0)
    (hu : b ≤ 1) (he : e < b) (he0 : 0 ≤ e) :
    Uniform a e (error F) := by
  intro A hA
  obtain ⟨C,hC,h⟩ := charge_bound h (he0.trans_lt he) hu he he0 hA
    (by linarith : 0 ≤ A+2)
  refine ⟨C+4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hh hx hl
  have hp := zero_lt_one.trans_le hx
  have hlp := zero_lt_one.trans_le hl
  let D := (log X)^(A+2)
  have hd : 1 ≤ D := Real.one_le_rpow hl (by linarith)
  have hd' := zero_lt_one.trans_le hd
  refine ⟨fun q => charge F X D q + X/D*(1/(q.totient:ℝ)),?_,?_⟩
  · intro q _
    refine ⟨add_nonneg (charge_nn ..) (by positivity),fun y hy => ?_⟩
    exact mesh_error hp hd (hf q) (h0 q) (le_trans (by norm_num) hy.1) hy.2
  rw [sum_add_distrib,← mul_sum,add_mul,add_div]
  refine add_le_add hh ?_
  have hq := (Real.rpow_le_rpow_of_exponent_le hx (he.le.trans hu)).trans_eq (Real.rpow_one X)
  refine (mul_le_mul_of_nonneg_left (costs (a:=a) hl hq) (by positivity : 0 ≤ X/D)).trans_eq ?_
  dsimp [D]
  rw [Real.rpow_add hlp, Real.rpow_two]
  field_simp

theorem supError_le (hx : 2 ≤ X) (h : ∀ y ∈ Set.Icc 2 X, |G y q| ≤ C) :
    supError G X q ≤ C := by
  refine csSup_le ((Set.nonempty_Icc.mpr hx).image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

theorem Uniform.eventual (h : Uniform a e G) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ classes a (X^e), supError G X q ≤ C*X/(log X)^A := by
  obtain ⟨C,hC,hh⟩ := h A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with X h hx
  obtain ⟨V,hV,hC⟩ := h
  exact (sum_le_sum (fun q hq => supError_le hx (hV q hq).2)).trans hC

end FixedPrime

end
end
end Complements
