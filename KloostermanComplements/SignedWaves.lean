module

public import KloostermanComplements.TetrahedronWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed Fourier expansion on the four lower and four upper vertices -/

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

def phase4 (A X : Tet (ZMod p)) :=
  wave A.1.1 X.1.1 * star (wave A.1.2 X.1.2) *
  star (wave A.2.1 X.2.1) * star (wave A.2.2 X.2.2)

def zip4 {α β : Type*} (X : Tet α) (Y : Tet β) :=
  tet (X.1.1,Y.1.1) (X.1.2,Y.1.2) (X.2.1,Y.2.1) (X.2.2,Y.2.2)

omit [NeZero h] in
theorem signed_expand (V : Cylinder h p → ℂ) (m : Tet (ZMod h)) (X : Tet (ZMod p)) :
    signed V (zip4 m X) = ∑ A, amp V m A * phase4 A X := by
  let G (a : ZMod h) (x ξ : ZMod p) := row V a ξ * wave ξ x
  have he (a : ZMod h) (x : ZMod p) : V (a,x) = ∑ ξ, G a x ξ :=
    (inversion (fun t => V (a,t)) x).symm
  simp only [signed,zip4,tet,he,star_sum]
  rw [four_expand (G m.1.1 X.1.1) (fun ξ => star (G m.1.2 X.1.2 ξ))
    (fun ξ => star (G m.2.1 X.2.1 ξ)) (fun ξ => star (G m.2.2 X.2.2 ξ))]
  refine sum_congr rfl fun A _ => ?_
  simp only [amp,phase4,G,star_mul]
  ring

def crossWave (A B : Tet (ZMod p)) (u v w : ZMod p) :=
  star (wave (first A B) u) * star (wave (second A B) v) * star (wave (third A B) w)

theorem cross_unit (A B : Tet (ZMod p)) (u v w : ZMod p) :
    ‖crossWave A B u v w‖ = 1 := by
  simp only [crossWave,norm_mul,norm_star,wave_norm,one_mul]

theorem signed_identity (A B : Tet (ZMod p)) (x u v w : ZMod p) :
    phase4 A (front x u v w) * star (phase4 B (back x u v w)) =
      wave (charge A-charge B) x * crossWave A B u v w := by
  simp only [phase4,front,back,tet,crossWave,wave,Complex.star_def,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  unfold first second third charge
  ring

def tri (V : Cylinder h p → ℂ) (x u v w : Cylinder h p) :=
  diff (diff (diff V w) v) u x

omit [NeZero h] in
theorem tri_expand (V : Cylinder h p → ℂ) (a i j k : ZMod h) (x u v w : ZMod p) :
    tri V (a,x) (i,u) (j,v) (k,w) =
      ∑ A, ∑ B, amp V (front a i j k) A * star (amp V (back a i j k) B) *
        crossWave A B u v w * wave (charge A-charge B) x := by
  rw [tri,cube_halves]
  change signed V (zip4 (front a i j k) (front x u v w)) *
    star (signed V (zip4 (back a i j k) (back x u v w))) = _
  rw [signed_expand,signed_expand,star_sum,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [star_mul]
  have hw := signed_identity A B x u v w
  rw [mul_assoc (amp _ _ _ * _),mul_comm (crossWave _ _ _ _ _) _,← hw]
  ring

omit [NeZero h] in
theorem tri_average (V : Cylinder h p → ℂ) (a i j k : ZMod h) (u v w : ZMod p) :
    (𝔼 x, (tri V (a,x) (i,u) (j,v) (k,w)).re) =
      ∑ A, ∑ B, if charge A = charge B then
       (amp V (front a i j k) A * star (amp V (back a i j k) B) *
        crossWave A B u v w).re else 0 := by
  rw [← expect_re]
  simp only [tri_expand,expect_sum_comm,← mul_expect,wave_mean,sub_eq_zero,Complex.re_sum]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by split <;> simp

end Spectrum

end
end
end Complements
