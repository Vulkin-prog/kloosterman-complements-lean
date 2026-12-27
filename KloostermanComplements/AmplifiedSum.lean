module

public import KloostermanComplements.SampleSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linearization and the first Cauchy inequality with a common pool of primes -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def response (M N : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) (q : ℤ) :=
  ∑ n ∈ dyad N, ∑ m ∈ dyad M with q ∣ m*n-a, F m * ξ n

def raw (M N Q : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) :=
  ∑ q ∈ dyad Q with IsCoprime q a, ‖response M N a F ξ q‖

def polar (z : ℂ) := conj z / (‖z‖:ℂ)

theorem polar_norm (z : ℂ) : ‖polar z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [polar,hz]
  simp [polar,norm_ne_zero_iff.mpr hz]

theorem polar_apply (z : ℂ) : polar z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [polar,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,← Complex.sq_norm,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by simpa using hz)]

variable (w : Setting) (F ξ γ : ℤ → ℂ)

def signalA (F γ : ℤ → ℂ) (a : Atom) := γ a.q * F a.m

theorem amplify :
    (∑ a ∈ samples w, ξ (key a).1 * signalA F γ a) =
      (w.pool.card:ℂ) * ∑ q ∈ dyad w.Q with IsCoprime q w.a,
        γ q * response w.M w.N w.a F ξ q := by
  rw [samples,sum_filter,sum_image pack_inj.injOn,sum_product,sum_filter,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_product,pack,key,signalA]
  by_cases hc : IsCoprime q w.a
  · simp only [hc,true_and,ite_true,response,mul_sum,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    refine sum_congr rfl fun m _ => ?_
    simp [mul_assoc,mul_comm,mul_left_comm]
  · simp [hc]

theorem amplify_raw :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
    ‖∑ a ∈ samples w, ξ (key a).1 * signalA F γ a‖ =
      w.pool.card * raw w.M w.N w.Q w.a F ξ := by
  let γ (q : ℤ) := polar (response w.M w.N w.a F ξ q)
  refine ⟨γ,fun _ => polar_norm _,?_⟩
  rw [amplify,norm_mul,Complex.norm_natCast,raw]
  simp only [γ,polar_apply,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

def keys (w : Setting) := Plane.axis w.upper ×ˢ Plane.axis w.upper

theorem key_mem (a : Atom) (ha : a ∈ samples w) : key a ∈ keys w := by
  rw [mem_samples] at ha
  have hn := ha.npos
  have he := Int.emod_nonneg (a.q*a.p) hn.ne'
  have hl := Int.emod_lt_of_pos (a.q*a.p) hn
  rw [keys,key,mem_product,mem_axis,mem_axis]
  have hm : (0:ℝ) ≤ ((a.q*a.p % a.n:ℤ):ℝ) := by exact_mod_cast he
  rw [abs_of_pos (by exact_mod_cast hn : 0 < (a.n:ℝ)),abs_of_nonneg hm]
  exact ⟨ha.nsize.2,(Int.cast_le.mpr hl.le).trans ha.nsize.2⟩

theorem key_card : ((keys w).card:ℝ) ≤ w.Y^2*w.x^13 := by
  have hh : 1 ≤ w.upper := one_le_mul_of_one_le_of_one_le w.yone (one_le_pow₀ w.xone)
  have he := square_size hh
  refine he.trans ?_
  have hy := w.yp
  have hx := w.xp
  unfold Setting.upper
  calc
    _ ≤ w.x*(w.Y*w.x^6)^2 := mul_le_mul_of_nonneg_right (by linarith [w.big]) (sq_nonneg _)
    _ = _ := by ring

theorem first_square (hx : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
      (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ)^2 ≤
        w.Y^2*w.x^13*‖∑ e ∈ links w, doubled (signalA F γ) e‖ := by
  obtain ⟨γ,hg,he⟩ := amplify_raw w F ξ
  refine ⟨γ,hg,?_⟩
  rw [← he]
  exact square_by key (key_mem w) (key_card w) (fun u => ξ u.1) (fun _ => hx _) _

end Amplification

end
end
end Complements
