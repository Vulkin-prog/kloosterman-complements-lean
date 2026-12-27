module

public import KloostermanComplements.WindowDifference
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive real part after aligning the translated packet -/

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

theorem close_phase {x y : ℝ} (he : Near (x-y) (1/16)) :
    1/2 ≤ (additive y * star (additive x)).re := by
  obtain ⟨i,hi⟩ := he
  have hh : ‖additive x - additive y‖ ≤ 1/2 := by
    have hu := Plane.additive_lip x (y+i)
    rw [additive_period,← sub_sub] at hu
    exact hu.trans ((mul_le_mul (by linarith [Real.pi_lt_four] : 2*π ≤ 8) hi (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num))
  have hz : additive x*star (additive x) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Plane.additive_norm]
    norm_num
  have ht := Complex.abs_re_le_norm ((additive x-additive y)*star (additive x))
  rw [norm_mul,norm_star,Plane.additive_norm,mul_one,sub_mul,hz,Complex.sub_re,Complex.one_re] at ht
  linarith [(abs_le.mp (ht.trans hh)).2]

theorem phase_lock (hi : |(i:ℝ)| *(2*r) ≤ 1/16)
    (ht : Near (m*frac α-b) (2*r)) :
    1/2 ≤ (additive (i*b)*star (wave α ((i:ZMod p)*m))).re := by
  rw [← Int.cast_mul,wave_frac]
  exact close_phase ((ht.mul i).change (by rw [Int.cast_mul];ring) hi)

theorem aligned_term (hw : Width p r) (hi : |(i:ℝ)| *(2*r) ≤ 1/16)
    (W : ZMod p → ℂ) (α : ZMod p) (b : ℝ) (m : ℤ) :
    mask r b ((m:ZMod p)*α) * ‖ft W α‖^2 ≤
      2 * (additive (i*b) * (ft (project r b m W) α *
        star (ft W α * wave α ((i:ZMod p)*m)))).re := by
  by_cases hh : mask r b ((m:ZMod p)*α) = 0
  · simp [ft_project,hh]
  have he := phase_lock hi ((move_near (mod_mul m α) b).mp (mask_support hw hh))
  have hn := mul_nonneg (mask_nn r b ((m:ZMod p)*α)) (sq_nonneg ‖ft W α‖)
  have hc : additive (i*b) * (ft (project r b m W) α * star (ft W α * wave α ((i:ZMod p)*m))) =
      ((mask r b ((m:ZMod p)*α) * ‖ft W α‖^2 : ℝ):ℂ) *
        (additive (i*b) * star (wave α ((i:ZMod p)*m))) := by
    rw [ft_project,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
      ← Complex.star_def,star_mul]
    ring
  rw [hc,Complex.re_ofReal_mul]
  linarith [mul_le_mul_of_nonneg_left he hn]

theorem aligned_row (hw : Width p r) (hi : |(i:ℝ)| *(2*r) ≤ 1/16)
    (W : ZMod p → ℂ) (b : ℝ) (m : ℤ) :
    captured r b m W ≤ 2*(additive (i*b) *
      (𝔼 x, project r b m W x * star (W (x+(i:ZMod p)*m)))).re := by
  rw [pairing _ (fun x : ZMod p => W (x+(i:ZMod p)*(m:ZMod p))),mul_sum,Complex.re_sum,mul_sum]
  simp_rw [ft_shift]
  exact sum_le_sum fun α _ => aligned_term hw hi W α b m

end Products

end
end
end Complements
