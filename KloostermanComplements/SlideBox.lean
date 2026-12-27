module

public import KloostermanComplements.SlidePhases
public import KloostermanComplements.TetrahedronCS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding each fixed box by the compatible frequency pairs -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {E F : ℝ}

theorem shifted_sum {ι : Type*} (h : ℕ) [NeZero h] (r s t D E F : ℝ) (u : Finset ι)
    (G : ZMod p → ZMod p → ZMod p → ι → ℝ) :
    shiftedProduct h r s t D E F (fun a b c => ∑ i ∈ u, G a b c i) =
      ∑ i ∈ u, shiftedProduct h r s t D E F (fun a b c => G a b c i) := by
  simp only [shiftedProduct,Kernel.run_sum]

def fixed (r s t D E F : ℝ) (V : Cylinder h p → ℂ)
    (a i j k : ZMod h) (u v w : ZMod p) :=
  shiftedProduct h r s t D E F (fun x y z =>
    𝔼 b, (tri V (a,b) (i,u+x) (j,v+y) (k,w+z)).re)

def paired (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (A B : Tet (ZMod p))
    (u v w : ZMod p) :=
  (amp V m A * star (amp V n B) * crossWave A B u v w).re

def accepted (V : Cylinder h p → ℂ) (m n : Tet (ZMod h))
    (r s t D E F : ℝ) (u v w : ZMod p) (A B : Tet (ZMod p)) :=
  if charge A = charge B then
    majorant r D (first A B) * (majorant s E (second A B) *
      (majorant t F (third A B) * paired V m n A B u v w)) else 0

theorem fixed_formula (r s t D E F : ℝ) (V : Cylinder h p → ℂ)
    (a i j k : ZMod h) (u v w : ZMod p) :
    fixed r s t D E F V a i j k u v w =
      ∑ A, ∑ B, accepted V (front a i j k) (back a i j k) r s t D E F u v w A B := by
  simp only [fixed,tri_average,shifted_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  by_cases hh : charge A = charge B
  · simp only [hh,ite_true,accepted,paired,shifted_cross]
  · simp only [hh,ite_false,accepted,shiftedProduct,Kernel.zero]

omit [NeZero h] in
theorem paired_bound (V : Cylinder h p → ℂ) (m n : Tet (ZMod h))
    (A B : Tet (ZMod p)) (u v w : ZMod p) :
    paired V m n A B u v w ≤ ‖amp V m A‖ * ‖amp V n B‖ := by
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul,cross_unit,mul_one,norm_mul,norm_star]

def factor (r : ℝ) (q : ℤ) (ξ : ZMod p) := mask r 0 ((q:ZMod p)*ξ)

omit [NeZero p] in
theorem factor_nn (r : ℝ) (q : ℤ) (ξ : ZMod p) : 0 ≤ factor r q ξ := mask_nn ..

theorem factor_support (hr : Width p r) {ξ : ZMod p} (hh : factor r q ξ ≠ 0) :
    Near (q*frac ξ) (2*r) := by
  have he := mask_support hr hh
  rw [sub_zero,swap_near (mod_mul ..)] at he
  exact he

omit [NeZero h] in
theorem fixed_term (hr : Width p r) (hs : Width p s) (ht : Width p t)
    (he : charge A = charge B) (V : Cylinder h p → ℂ) (m n : Tet (ZMod h))
    (q k l : ℤ) :
    factor r q (first A B) * (factor s k (second A B) *
      (factor t l (third A B) * (‖amp V m A‖ * ‖amp V n B‖))) ≤
      if (A,B) ∈ links V m n r s t q k l then ‖amp V m A‖ * ‖amp V n B‖ else 0 := by
  by_cases hh : (A,B) ∈ links V m n r s t q k l
  · rw [ite_eq_left hh]
    exact (mul_le_of_le_one_left
      (mul_nonneg (factor_nn ..) (mul_nonneg (factor_nn ..) (by positivity)))
      (mask_upper hr _ _)).trans ((mul_le_of_le_one_left
        (mul_nonneg (factor_nn ..) (by positivity)) (mask_upper hs _ _)).trans
        (mul_le_of_le_one_left (by positivity) (mask_upper ht _ _)))
  rw [ite_eq_right hh]
  apply le_of_eq
  by_contra hn
  obtain ⟨h₁,h'⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h₂,h''⟩ := mul_ne_zero_iff.mp h'
  obtain ⟨h₃,hab⟩ := mul_ne_zero_iff.mp h''
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hab
  exact hh (mem_links.mpr ⟨amp_live.mp (norm_ne_zero_iff.mp hx),amp_live.mp
    (norm_ne_zero_iff.mp hy),he,factor_support hr h₁,factor_support hs h₂,factor_support ht h₃⟩)

end Spectrum

end
end
end Complements
