module

public import KloostermanComplements.KernelDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary logarithmic bounds under simultaneous translation -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {a₀ t u v χ y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {b₀ : ℤ}

theorem log_upper (hu : 0 < u) (hv : 0 < v) : log u - log v ≤ (u-v)/v := by
  rw [← log_div hu.ne' hv.ne',sub_div,div_self hv.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hu hv)

theorem log_lower (hu : 0 < u) (hv : 0 < v) : (u-v)/u ≤ log u - log v := by
  have he := log_upper hv hu
  rw [← neg_le_neg_iff,neg_sub,← neg_div,neg_sub]
  exact he

theorem log_abs (hl : 0 < L) (hu : L ≤ u) (hv : L ≤ v) :
    |log u - log v| ≤ |u-v|/L := by
  have ha := hl.trans_le hu
  have hb := hl.trans_le hv
  rw [abs_sub_le_iff]
  constructor
  · exact (log_upper ha hb).trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) hl hv)
  rw [abs_sub_comm u]
  exact (log_upper hb ha).trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) hl hu)

theorem log_shift (hy : X ≤ y) (hu : X/4 ≤ u) (hx : 0 < X) :
    |(log (y+1)-log (u+1)) - (log y-log u)| ≤ 4* |y-u|/X^2 := by
  have hp := hx.trans_le hy
  have hq : 0 < u := by linarith
  have h : X^2/4 ≤ y*u := by
    nlinarith [mul_le_mul hy hu (by positivity) hp.le]
  have hw := log_abs (show 0 < X^2/4 by positivity)
    (show X^2/4 ≤ y*(u+1) by linarith) (show X^2/4 ≤ (y+1)*u by linarith)
  rw [log_mul hp.ne' (by positivity),log_mul (by positivity) hq.ne',
    show y*(u+1)-(y+1)*u = y-u by ring] at hw
  rw [show (log (y+1)-log (u+1))-(log y-log u) =
    -((log y+log (u+1))-(log (y+1)+log u)) by ring,abs_neg]
  exact hw.trans_eq (by ring)

theorem log_error (hy : X ≤ y) (hu : X/4 ≤ u) (hx : 0 < X) :
    |(log y-log u) - (y-u)/y| ≤ 4* |y-u|^2/X^2 := by
  have hp := hx.trans_le hy
  have hq : 0 < u := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (log_lower hp hq)),sq_abs]
  calc
    _ ≤ (y-u)/u - (y-u)/y := sub_le_sub (log_upper hp hq) le_rfl
    _ = (y-u)^2/(y*u) := by field_simp
    _ ≤ (y-u)^2/(X^2/4) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by nlinarith [mul_le_mul hy hu (by positivity) hp.le])
    _ = _ := by ring

theorem log_guard (hy : 0 < y) (hu : 0 < u) (hY : y ≤ 6*X) (hU : u ≤ 6*X)
    (ht : 0 < T) :
    Guard (y-u) (T/X* |y-u|) (T*(log y-log u)) := by
  unfold Guard
  have hl (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (he : b ≤ a) (hs : a ≤ 6*X) :
      T/X*(a-b) ≤ 6*(T*(log a-log b)) := by
    calc
      _ = 6*(T*((a-b)/(6*X))) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_left (sub_nonneg.mpr he) ha hs).trans
            (log_lower ha hb)) ht.le) (by norm_num)
  split_ifs with h
  · rw [abs_of_nonneg h]
    exact hl y u hy hu (sub_nonneg.mp h) hY
  rw [abs_of_neg (not_le.mp h),neg_sub]
  exact (hl u y hu hy (by linarith) hU).trans_eq (by ring)

end FourierModel

end
end
end Complements
