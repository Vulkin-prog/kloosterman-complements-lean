module

public import KloostermanComplements.FormSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier expansion of an arbitrary periodic coefficient with linear cost in the modulus -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Periodic
variable {d : ℕ} [NeZero d]

def basisFn (j a : Residue d) : ℂ := ZMod.stdAddChar (dot j a)

theorem orthogonal (a b : Residue d) :
    ∑ j : Residue d, basisFn j a * conj (basisFn j b) =
      if a = b then (d:ℂ)^2 else 0 := by
  have he (j : Residue d) : basisFn j a * conj (basisFn j b) =
      ZMod.stdAddChar (j.1*(a.1-b.1)) * ZMod.stdAddChar (j.2*(a.2-b.2)) := by
    rw [basisFn,basisFn,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    unfold dot
    ring
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,FreeNumerator.char_orthogonal,sub_eq_zero,
    Prod.ext_iff]
  by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;> simp [h,k,sq]

def coef (f : Residue d → ℂ) (j : Residue d) : ℂ :=
  ∑ a, f a * basisFn j a

theorem inversion (f : Residue d → ℂ) (b : Residue d) :
    (∑ j, coef f j * conj (basisFn j b)) = f b * (d:ℂ)^2 := by
  simp only [coef,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← mul_sum,orthogonal]

theorem parseval (f : Residue d → ℂ) :
    (∑ j, ‖coef f j‖^2) = (d:ℝ)^2 * ∑ a, ‖f a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
  have he (j : Residue d) : coef f j * conj (coef f j) =
      ∑ a, conj (f a) * (coef f j * conj (basisFn j a)) := by
    have H : conj (coef f j) = ∑ a, conj (f a * basisFn j a) := by
      unfold coef
      exact map_sum _ _ _
    rw [H,mul_sum]
    exact sum_congr rfl fun a _ => by rw [map_mul]; ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,inversion,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

theorem mass {f : Residue d → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1) :
    ∑ j, ‖coef f j‖ ≤ (d:ℝ)^3 := by
  have hh : ∑ a, ‖f a‖^2 ≤ (d:ℝ)^2 := calc
    _ ≤ ∑ _ : Residue d, (1:ℝ) :=
      sum_le_sum fun a _ => pow_le_one₀ (norm_nonneg _) (hf a)
    _ = _ := by simp [Residue,ZMod.card,sq]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun j => ‖coef f j‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,parseval] at hc
  have he : (Fintype.card (Residue d):ℝ) = (d:ℝ)^2 := by simp [Residue,ZMod.card,sq]
  rw [he] at hc
  apply le_of_sq_le_sq _ (by positivity)
  exact hc.trans (calc
    _ ≤ (d:ℝ)^2*((d:ℝ)^2*(d:ℝ)^2) := by gcongr
    _ = _ := by ring)

def freq (j : Residue d) :=
  frequency (1,0) j.1 + frequency (0,1) j.2

theorem wave_eq (j : Residue d) (x : Point) :
    wave (freq j) x = conj (basisFn j (red d x)) := by
  rw [freq,wave_add,← mode_wave,← mode_wave,basisFn,← AddChar.map_neg_eq_conj]
  simp [Sampling.Arc.mode,red,dot,AddChar.map_add_eq_mul]
  exact mul_comm _ _

theorem test {f : Residue d → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1)
    {s : Finset Point} {F : Point → ℂ} {B : ℝ} (h : Tests s F B) :
    ‖∑ x ∈ s, f (red d x) * F x‖ ≤ (d:ℝ)*B := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos _
  have HE :
      (∑ x ∈ s, f (red d x) * F x) * (d:ℂ)^2 =
        ∑ j, coef f j * ∑ x ∈ s, wave (freq j) x * F x := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun x _ => ?_
    simp only [wave_eq,← mul_assoc,← sum_mul,inversion]
    ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  calc
    _ = ‖(∑ x ∈ s, f (red d x) * F x) * (d:ℂ)^2‖ := by simp
    _ ≤ ∑ j, ‖coef f j‖ * B := by
      rw [HE]
      exact (norm_sum_le _ _).trans <| sum_le_sum fun j _ =>
        (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
    _ ≤ (d:ℝ)^3 * B := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mass hf) h.nonneg
    _ = _ := by ring

end Periodic

end Columns

end Plane

end
end
end Complements
