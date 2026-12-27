module

public import KloostermanComplements.TentOperator
public import KloostermanComplements.FrameCount
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A positive Fourier majorant for a short interval of translations -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}

structure KernelSize (p k : ℕ) (U : ℝ) : Prop where
  long : 1 ≤ U
  pos : 0 < k
  small : 16*U*k ≤ p
  lower : (p:ℝ) ≤ 32*U*k

omit [NeZero p] in
theorem finite_size (hu : 1 ≤ U) (hp : 32*U ≤ p) : KernelSize p ⌊p/(16*U)⌋₊ U := by
  have ht := zero_lt_one.trans_le hu
  have hl : 2 ≤ (p:ℝ)/(16*U) := by rw [le_div_iff₀ (by positivity)];linarith
  have hh := Nat.lt_floor_add_one ((p:ℝ)/(16*U))
  have hh' := Nat.floor_le (show 0 ≤ (p:ℝ)/(16*U) by positivity)
  have he : (0:ℝ) < ⌊(p:ℝ)/(16*U)⌋₊ := by linarith
  refine ⟨hu,by exact_mod_cast he,?_,?_⟩
  · rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp hh'
  rw [div_lt_iff₀ (by positivity)] at hh
  linarith

omit [NeZero p] in
theorem KernelSize.bound (ks : KernelSize p k U) : 2*U < p ∧ k ≤ p := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast ks.pos
  have h₂ : (k:ℝ) ≤ U*k := le_mul_of_one_le_left (by positivity) ks.long
  have h₃ := le_mul_of_one_le_right (zero_le_one.trans ks.long) h₁
  exact ⟨by linarith [ks.small,ks.long],by exact_mod_cast (show (k:ℝ) ≤ p by linarith [ks.small])⟩

theorem short_phase (ks : KernelSize p k U) (hi : e ∈ range k) (hm : m ∈ Plane.axis U) :
    1/2 ≤ (wave (e:ZMod p) (m:ZMod p)).re := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ht : (e:ℝ) < k := by exact_mod_cast mem_range.mp hi
  have hh : e < p := (mem_range.mp hi).trans_le ks.bound.2
  have hu := zero_lt_one.trans_le ks.long
  have hx : |(m:ℝ)*(e/p)-0| ≤ 1/16 := by
    rw [sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (e:ℝ)/p)]
    refine (mul_le_mul (Plane.mem_axis.mp hm) (div_le_div_of_nonneg_right ht.le hp.le)
      (by positivity) hu.le).trans ?_
    field_simp
    linarith [ks.small]
  rw [wave_frac,frac,ZMod.val_natCast_of_lt hh]
  have he := (Plane.additive_lip ((m:ℝ)*(e/p)) 0).trans
    (mul_le_mul (show 2*π ≤ 8 by linarith [Real.pi_lt_four]) hx (abs_nonneg _) (by norm_num))
  have hl := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,show additive 0 = 1 by simp [additive],Complex.one_re] at hl
  linarith [(abs_le.mp hl).1]

theorem short_weight (ks : KernelSize p k U) (hm : m ∈ Plane.axis U) :
    1 ≤ 128*U*weight k (m:ZMod p) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hk : (0:ℝ) < k := by exact_mod_cast ks.pos
  have hu := zero_lt_one.trans_le ks.long
  have he : (k:ℝ)/2 ≤ ‖dirichlet k (m:ZMod p)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [dirichlet,Complex.re_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun e he => short_phase ks he hm)
    rw [sum_const,nsmul_eq_mul,card_range]
    ring
  rw [weight]
  have hi := pow_le_pow_left₀ (by positivity) he 2
  field_simp
  linarith [mul_le_mul_of_nonneg_left hi hu.le,
    mul_le_mul_of_nonneg_right ks.lower hk.le]

theorem axis_lower (hu : 1 ≤ U) : U ≤ (Plane.axis U).card := by
  have hh := Int.floor_nonneg.mpr (zero_le_one.trans hu)
  rw [Plane.axis, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.lt_floor_add_one U]

omit [NeZero p] in
theorem inject_interval (hp : 2*U < p) :
    Set.InjOn (fun m : ℤ => (m:ZMod p)) ↑(Plane.axis U) := by
  intro i hi j hj he
  have h₁ := abs_le.mp (Plane.mem_axis.mp hi)
  have h₂ := abs_le.mp (Plane.mem_axis.mp hj)
  have hh : |(i:ℝ)-j| < p := by rw [abs_lt];constructor <;> linarith
  have ht : |i-j| < (p:ℤ) := by exact_mod_cast hh
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j p).mp he
  rw [abs_lt] at ht
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

theorem short_mean (ks : KernelSize p k U) {F : ZMod p → ℝ} (hf : ∀ i, 0 ≤ F i) :
    (𝔼 m ∈ Plane.axis U, F (m:ZMod p)) ≤ 128*∑ y, weight k y * F y := by
  have hh := axis_lower ks.long
  have hl := zero_lt_one.trans_le ks.long
  have he : ∑ m ∈ Plane.axis U, F (m:ZMod p) ≤
      ∑ y, 128*U*(weight k y * F y) := by
    refine sum_le_sum_of_injOn _ (inject_interval ks.bound.1) (subset_univ _)
      (fun i hi => ?_) (fun i _ _ => mul_nonneg (by positivity) (mul_nonneg (weight_nn ..) (hf i)))
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hf _) (short_weight ks hi)
  refine le_of_mul_le_mul_left ?_ (hl.trans_le hh)
  rw [card_mul_expect]
  rw [← mul_sum] at he
  exact he.trans ((le_of_eq (by ring : _ = U*(128*∑ y, weight k y * F y))).trans
    (mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => mul_nonneg (weight_nn ..) (hf _)))))

end Products

end
end
end Complements
