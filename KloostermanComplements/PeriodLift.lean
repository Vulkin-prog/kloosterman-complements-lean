module

public import KloostermanComplements.PeakTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier coefficients under enlargement of the period -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

variable {q r l d : ℕ} [NeZero q] [NeZero r] [NeZero l] [NeZero d]
  {V : ZMod q → ℂ} {W : ZMod r → ℂ} {F G : ZMod p → ℂ}
  {R S : ℝ} {a₁ a₂ : ℤ}

def frequency (_h : q ∣ p) (ν : ZMod q) : ZMod p :=
  ((ν.val * (p/q) : ℕ):ZMod p)

theorem frequency_val (h : q ∣ p) (ν : ZMod q) :
    (frequency h ν).val = ν.val * (p/q) := by
  have ht := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos q)
  exact ZMod.val_cast_of_lt ((Nat.mul_lt_mul_of_pos_right ν.val_lt ht).trans_eq
    (Nat.mul_div_cancel' h))

theorem frequency_inj (h : q ∣ p) : Function.Injective (frequency h) := by
  have ht := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos q)
  intro x y he
  apply ZMod.val_injective
  apply Nat.eq_of_mul_eq_mul_right ht
  rw [← frequency_val h,← frequency_val h,he]

theorem frequency_frac (h : q ∣ p) (ν : ZMod q) : frac (frequency h ν) = frac ν := by
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  rw [frac,frac,frequency_val,div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show ν.val*(p/q)*q = ν.val*p by rw [mul_assoc,Nat.div_mul_cancel h])

omit [NeZero p] in
theorem frequency_killed (h : q ∣ p) (ν : ZMod q) : (q:ZMod p) * frequency h ν = 0 := by
  rw [frequency,← Nat.cast_mul,mul_left_comm q,Nat.mul_div_cancel' h]
  simp

def liftPeriod (h : q ∣ p) (V : ZMod q → ℂ) (z : ZMod p) :=
  V (ZMod.castHom h (ZMod q) z)

omit [NeZero p] [NeZero q] in
theorem lift_int (h : q ∣ p) (V : ZMod q → ℂ) (z : ℤ) :
    liftPeriod h V (z:ZMod p) = V z := by rw [liftPeriod,map_intCast]

theorem lift_sum (h : q ∣ p) (V : ZMod q → ℂ) (z : ZMod p) :
    liftPeriod h V z = ∑ ν : ZMod q, ft V ν * wave (frequency h ν) z := by
  have hz : ((z.val:ℤ):ZMod p) = z := by simp
  rw [← hz,lift_int,← inversion V (z.val:ℤ)]
  exact sum_congr rfl fun ν _ => by rw [wave_frac,wave_frac,frequency_frac]

theorem lift_ft (h : q ∣ p) (V : ZMod q → ℂ) (ξ : ZMod p) :
    ft (liftPeriod h V) ξ =
      ∑ ν : ZMod q, if frequency h ν = ξ then ft V ν else 0 := by
  rw [ft]
  simp only [lift_sum,sum_mul,expect_sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  simp_rw [mul_assoc,← mul_expect,orth]
  split <;> simp

theorem lift_support (h : q ∣ p) (hn : ft (liftPeriod h V) ξ ≠ 0) :
    ∃ ν : ZMod q, frequency h ν = ξ := by
  by_contra! hh
  exact hn (by rw [lift_ft]; exact sum_eq_zero fun ν _ => ite_eq_right (hh ν))

theorem lift_coeff (h : q ∣ p) (V : ZMod q → ℂ) (ν : ZMod q) :
    ft (liftPeriod h V) (frequency h ν) = ft V ν := by
  rw [lift_ft]
  simp [Function.Injective.eq_iff (frequency_inj h)]

def FourierBound (q : ℕ) (F : ZMod p → ℂ) (U : ℝ) :=
  ∀ ξ, ‖ft F ξ‖ ≤ U ∧ (ft F ξ ≠ 0 → (q:ZMod p)*ξ = 0)

theorem lift_bound (h : q ∣ p) (he : ∀ ν, ‖ft V ν‖ ≤ U) :
    FourierBound q (liftPeriod h V) U := by
  intro ξ
  by_cases hn : ft (liftPeriod h V) ξ = 0
  · rw [hn,norm_zero]
    exact ⟨(norm_nonneg _).trans (he 0),fun hf => (hf rfl).elim⟩
  obtain ⟨ν,rfl⟩ := lift_support h hn
  rw [lift_coeff]
  exact ⟨he _,fun _ => frequency_killed h ν⟩

omit [NeZero q] in
theorem shift_bound (hf : FourierBound q F U) (x : ZMod p) :
    FourierBound q (fun y => F (y+x)) U := by
  intro ξ
  rw [ft_shift,norm_mul,wave_norm,mul_one]
  exact ⟨(hf ξ).1,fun h => (hf ξ).2 (left_ne_zero_of_mul h)⟩

end Peaks

end
end
end Complements
