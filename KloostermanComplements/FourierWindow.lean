module

public import KloostermanComplements.WindowVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A periodic multiplier in an interval of bounded variation -/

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

variable {u : ℕ → ℂ}

def band (m : ℕ) (K : ℝ) (ξ : ZMod p) :=
  (m:ℝ)⁻¹ * ∑ a ∈ range m, kernel K (node m a) ξ

omit [NeZero p] in
theorem band_nn (hk : 1 ≤ K) (m : ℕ) (ξ : ZMod p) : 0 ≤ band m K ξ :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => kernel_nonneg hk _ _)

def timesPeriod (p : ℕ) [NeZero p] (V : ZMod q → ℂ) (u : ℕ → ℂ) (x : ZMod p) :=
  u x.val * V (x.val:ZMod q)

theorem ft_times (V : ZMod q → ℂ) (u : ℕ → ℂ) (ξ : ZMod p) :
    ft (timesPeriod p V u) ξ =
      ∑ η, ft V η * (weightSum p u (star (additive (frac ξ - frac η))) / p) := by
  let f (i : ℕ) := u i * V (i:ZMod q) * star (wave ξ i)
  have he : ft (timesPeriod p V u) ξ = (∑ i ∈ range p, f i) / p := by
    rw [ft,Fintype.expect_eq_sum_div_card,ZMod.card,
      ← Plane.Columns.Grid.val_sum (T := p) f]
    simp only [f,timesPeriod,ZMod.natCast_zmod_val]
  have hi (i : ℕ) :
      f i = ∑ η, ft V η * (u i * star (additive (frac ξ - frac η)) ^ i) := by
    unfold f
    rw [← inversion V (i:ZMod q),mul_sum,sum_mul]
    exact sum_congr rfl fun η _ => by rw [← two_waves];ring
  rw [he]
  simp_rw [hi]
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun η _ => by rw [← mul_sum,weightSum,mul_div_assoc]

theorem ft_times_le (hw : Window p K u) (hk : 1 ≤ K) (hV : ∀ η, ‖ft V η‖ ≤ U/q)
    (ξ : ZMod p) : ‖ft (timesPeriod p V u) ξ‖ ≤ 2*U*band q K ξ := by
  rw [ft_times]
  refine (norm_sum_le _ _).trans ?_
  have hi (η : ZMod q) :
      ‖ft V η * (weightSum p u (star (additive (frac ξ - frac η))) / p)‖ ≤
      (2*U*(q:ℝ)⁻¹)*kernel K (frac η) ξ := by
    rw [norm_mul]
    refine (mul_le_mul (hV η) (window_decay hw hk (frac η) ξ)
      (norm_nonneg _) ((norm_nonneg _).trans (hV η))).trans_eq ?_
    ring
  refine (sum_le_sum fun η _ => hi η).trans_eq ?_
  rw [← mul_sum,band,mul_assoc (2*U)]
  exact congrArg (fun z => 2*U*((q:ℝ)⁻¹*z))
    (Plane.Columns.Grid.val_sum (T := q) (fun a => kernel K (node q a) ξ))

theorem common_period {v : ℕ → ℂ} (hw : Window p K v) (hk : 1 ≤ K)
    (hV : ∀ η, ‖ft V η‖ ≤ R/q) (hW : ∀ η, ‖ft W η‖ ≤ S/r)
    (a : ℤ) (ξ : ZMod p) :
    ‖ft (fun x : ZMod p => v x.val * (V ((x.val:ZMod q)+a) * star (W x.val))) ξ‖ ≤
      2*(R*S)*band (Nat.lcm q r) K ξ := by
  let m := Nat.lcm q r
  have : NeZero m := ⟨(Nat.lcm_pos (NeZero.pos q) (NeZero.pos r)).ne'⟩
  have hq : q ∣ m := Nat.dvd_lcm_left _ _
  have hr : r ∣ m := Nat.dvd_lcm_right _ _
  let Y (x : ZMod m) := liftPeriod hq V (x+a) * star (liftPeriod hr W x)
  have he (η : ZMod m) : ‖ft Y η‖ ≤ R*S/m :=
    lcm_product rfl (shift_bound (lift_bound hq hV) (a:ZMod m)) (lift_bound hr hW) η
  have hf : (fun x : ZMod p => v x.val * (V ((x.val:ZMod q)+a) * star (W x.val))) =
      timesPeriod p Y v := by
    funext x
    simp only [timesPeriod,Y,liftPeriod,map_add,map_natCast,map_intCast]
  rw [hf]
  exact ft_times_le hw hk he ξ

end Peaks

end
end
end Complements
