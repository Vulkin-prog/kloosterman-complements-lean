module

public import KloostermanComplements.IntegerHarmonics
public import KloostermanComplements.FourLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier completion of an integer box in two dimensions -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {p : ℕ} [NeZero p] {B S : ℝ} {F : Residue p → ℂ}

theorem point_inversion (S t : ℝ) (y : ZMod p) :
    ∑ j : ZMod p, transform S t j * ZMod.stdAddChar (-(j*y)) =
      ∑ x ∈ axis S, if (x:ZMod p) = y then additive (t*x) else 0 := by
  have he (j : ZMod p) (x : ℤ) :
      weighted t j x * ZMod.stdAddChar (-(j*y)) =
        additive (t*x) * ZMod.stdAddChar (j*((x:ZMod p)-y)) := by
    rw [weighted,mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  simp only [transform,mul_assoc,sum_mul,he,← mul_sum _ _ (p:ℂ)⁻¹]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,FreeNumerator.char_orthogonal]
  simp only [sub_eq_zero]
  split
  · have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    field_simp
  · simp

def wave (t : ℝ × ℝ) (x : Point) := additive (t.1*x.1 + t.2*x.2)

theorem wave_add (t u : ℝ × ℝ) (x : Point) :
    wave (t+u) x = wave t x * wave u x := by
  simp only [wave,Prod.fst_add,Prod.snd_add,← additive_add]
  congr 1
  ring

theorem wave_norm (t : ℝ × ℝ) (x : Point) : ‖wave t x‖ = 1 := additive_norm _

def fourier (S : ℝ) (t : ℝ × ℝ) (j : Residue p) :=
  transform S t.1 j.1 * transform S t.2 j.2

theorem fourier_mass (hS : 1 ≤ S) (p : ℕ) [NeZero p] (t : ℝ × ℝ) :
    ∑ j : Residue p, ‖fourier S t j‖ ≤ (fee p S)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [fourier,norm_mul,← mul_sum,← sum_mul]
  rw [sq]
  exact mul_le_mul (transform_mass hS p t.1) (transform_mass hS p t.2)
    (by positivity) (le_trans (by positivity) (transform_mass hS p t.1))

theorem square_inversion (S : ℝ) (t : ℝ × ℝ) (y : Residue p) :
    ∑ j : Residue p, fourier S t j * ZMod.stdAddChar (dot (-j) y) =
      ∑ x ∈ square S, if red p x = y then wave t x else 0 := by
  rw [Fintype.sum_prod_type,square,sum_product]
  have he (i j : ZMod p) : fourier S t (i,j) * ZMod.stdAddChar (dot (-(i,j)) y) =
      transform S t.1 i * ZMod.stdAddChar (-(i*y.1)) *
        (transform S t.2 j * ZMod.stdAddChar (-(j*y.2))) := by
    simp [fourier,dot,AddChar.map_add_eq_mul]
    ring
  simp only [he,← mul_sum,← sum_mul,point_inversion]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [red,Prod.ext_iff,wave,additive_add]
  split_ifs with h h₁ h₂ <;> simp_all

theorem square_completion (S : ℝ) (t : ℝ × ℝ) (F : Residue p → ℂ) :
    ∑ x ∈ square S, wave t x * F (red p x) =
      ∑ j : Residue p, fourier S t j * ∑ y, ZMod.stdAddChar (dot (-j) y) * F y := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset (Residue p)))]
  simp_rw [← sum_mul,square_inversion]
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset (Residue p)))]
  simp

def Tests (s : Finset Point) (F : Point → ℂ) (B : ℝ) :=
  ∀ t, ‖∑ x ∈ s, wave t x * F x‖ ≤ B

theorem tests_box (hS : 1 ≤ S) (hB : 0 ≤ B)
    (h : ∀ z, ‖∑ y, ZMod.stdAddChar (dot z y) * F y‖ ≤ B) :
    Tests (square S) (fun x => F (red p x)) ((fee p S)^2 * B) := by
  intro t
  rw [square_completion]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fourier_mass hS p t) hB)
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

theorem four_box {p : ℕ} [Fact p.Prime] (hS : 1 ≤ S) {u : Residue p} {A : Fin 3 → Residue p}
    {g : Fin 3 → ZMod p → ℂ} (ha : ∀ i, det u (A i) ≠ 0) (hn : det (A 0) (A 1) ≠ 0)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (f : ZMod p → ℂ) :
    Tests (square S) (fun x => product u A f g (red p x))
      ((3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 f) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : (fee p S)^2 * ((p:ℝ)^2 * gowersNorm 3 f) =
      (3*S + 4*Sampling.Arc.fee p * p)^2 * gowersNorm 3 f := by
    unfold fee
    field_simp
  rw [← h]
  refine tests_box hS (mul_nonneg (sq_nonneg _) (gowersNorm_nonneg 2 f)) fun z => ?_
  simpa only [ZMod.card] using phased_four ha hn hg f ZMod.stdAddChar z

end Columns

end Plane

end
end
end Complements
