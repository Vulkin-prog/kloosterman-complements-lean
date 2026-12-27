module

public import KloostermanComplements.SignedWaves
public import KloostermanComplements.HorizontalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Effect of horizontal averaging on three face characters -/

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

theorem augment_only (r D : ℝ) (G : Cylinder h p → ℝ) :
    (augment h p r D).run G = (augment h p r D).run (fun u => G (0,u.2)) := rfl

theorem augment_wave (h : ℕ) [NeZero h] (r D : ℝ) (ξ u : ZMod p) (z : ℂ) :
    (augment h p r D).run (fun v => (z*star (wave ξ (u+v.2))).re) =
      majorant r D ξ * (z*star (wave ξ u)).re := by
  let G (q : ℤ) := thick r q (h := h) (fun v => (z*star (wave ξ (u+v.2))).re)
  have he (q : ℤ) : G q = mask r 0 ((q:ZMod p)*ξ) * (z*star (wave ξ u)).re := by
    have hh := congrArg Complex.re (complex_thick r q ξ (z*star (wave ξ u)))
    have aux (a : ℝ) (b : ℂ) : ((a:ℂ)*b).re = a*b.re := by simp
    simp only [Complex.re_sum,aux] at hh
    refine Eq.trans ?_ hh
    refine sum_congr rfl fun y _ => ?_
    simp only [slide,wave_shift,star_mul]
    rw [mul_comm (star (wave ξ ((q:ZMod p)*y))),mul_assoc]
  change ∑ q ∈ denominators D, 6*G q = _
  simp only [he,majorant,sum_mul,mul_assoc]

def shiftedProduct (h : ℕ) [NeZero h] (r s t D E F : ℝ) (G : ZMod p → ZMod p → ZMod p → ℝ) :=
  (augment h p t F).run fun dw => (augment h p s E).run fun dv =>
    (augment h p r D).run fun du => G du.2 dv.2 dw.2

theorem cross_split (A B : Tet (ZMod p)) (u v w : ZMod p) (z : ℂ) :
    z * crossWave A B u v w =
      ((z * star (wave (third A B) w)) * star (wave (second A B) v)) *
        star (wave (first A B) u) := by
  unfold crossWave
  ring

theorem shifted_cross (h : ℕ) [NeZero h] (r s t D E F : ℝ)
    (A B : Tet (ZMod p)) (u v w : ZMod p) (z : ℂ) :
    shiftedProduct h r s t D E F
      (fun a b c => (z * crossWave A B (u+a) (v+b) (w+c)).re) =
      majorant r D (first A B) * (majorant s E (second A B) *
        (majorant t F (third A B) * (z * crossWave A B u v w).re)) := by
  simp only [shiftedProduct,cross_split,augment_wave,Kernel.mul]
  have hv (x y : ZMod p) : z * star (wave (third A B) y) * star (wave (second A B) x) *
      star (wave (first A B) u) = (z * star (wave (first A B) u)) *
      star (wave (third A B) y) * star (wave (second A B) x) := by ring
  simp only [hv,augment_wave,Kernel.mul]
  have hw (y : ZMod p) : (z * star (wave (first A B) u)) * star (wave (third A B) y) *
      star (wave (second A B) v) = ((z * star (wave (first A B) u)) *
      star (wave (second A B) v)) * star (wave (third A B) y) := by ring
  simp only [hw,augment_wave]

end Spectrum

end
end
end Complements
