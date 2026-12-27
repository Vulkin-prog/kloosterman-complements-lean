module

public import KloostermanComplements.CyclicTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two opposite tetrahedra and their four face coordinates -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

abbrev Tet (α : Type*) := (α × α) × (α × α)

def tet {α : Type*} (a b c d : α) : Tet α := ((a,b),(c,d))

def cert {α : Type*} (P : α → Prop) (A : Tet α) :=
  P A.1.1 ∧ P A.1.2 ∧ P A.2.1 ∧ P A.2.2

def prod4 {R α : Type*} [CommMonoid R] (f : α → R) (A : Tet α) :=
  f A.1.1 * f A.1.2 * f A.2.1 * f A.2.2

def signed {α : Type*} (f : α → ℂ) (A : Tet α) :=
  f A.1.1 * star (f A.1.2) * star (f A.2.1) * star (f A.2.2)

theorem signed_norm {α : Type*} (f : α → ℂ) (A : Tet α) :
    ‖signed f A‖ = prod4 (fun x => ‖f x‖) A := by simp [signed,prod4]

theorem tet_sum {α E : Type*} [Fintype α] [AddCommMonoid E] (G : Tet α → E) :
    (∑ A, G A) = ∑ a, ∑ b, ∑ c, ∑ d, G (tet a b c d) := by
  simp only [Tet,tet,Fintype.sum_prod_type]

theorem four_expand {α E : Type*} [Fintype α] [CommSemiring E] (f g h k : α → E) :
    (∑ a, f a)*(∑ b, g b)*(∑ c, h c)*(∑ d, k d) =
      ∑ A : Tet α, f A.1.1*g A.1.2*h A.2.1*k A.2.2 := by
  rw [tet_sum]
  simp only [tet,← mul_sum,← sum_mul]

variable {K : Type*} [AddCommGroup K]

def front (x u v w : K) := tet x (x+u) (x+v) (x+w)

def back (x u v w : K) := tet (x+u+v+w) (x+v+w) (x+u+w) (x+u+v)

def charge (A : Tet K) := A.1.1-A.1.2-A.2.1-A.2.2

def first (A B : Tet K) := A.1.2 + (charge B+B.1.2)
def second (A B : Tet K) := A.2.1 + (charge B+B.2.1)
def third (A B : Tet K) := A.2.2 + (charge B+B.2.2)

variable {A B : Tet K}

theorem first_swap (he : charge A = charge B) : first A B = first B A := by
  unfold first
  rw [he];abel

theorem second_swap (he : charge A = charge B) : second A B = second B A := by
  unfold second
  rw [he];abel

theorem third_swap (he : charge A = charge B) : third A B = third B A := by
  unfold third
  rw [he];abel

theorem first_face (he : charge A = charge B) :
    first A B = A.1.1 - A.2.1 - A.2.2 + B.1.2 := by
  rw [first,← he,charge];abel

theorem reconstruct (he : charge A = charge B) (ha : A.1.2 = B.1.2)
    (hb : A.2.1 = B.2.1) (hc : A.2.2 = B.2.2) : A = B := by
  unfold charge at he
  rw [ha,hb,hc] at he
  exact Prod.ext (Prod.ext (sub_left_inj.mp (sub_left_inj.mp (sub_left_inj.mp he))) ha)
    (Prod.ext hb hc)

theorem cube_halves (V : K → ℂ) (x u v w : K) :
    diff (diff (diff V w) v) u x =
      signed V (front x u v w)*star (signed V (back x u v w)) := by
  simp only [signed,front,back,tet,diff,multiplicativeDerivative,star_mul,star_star]
  ring

end Spectrum

end
end
end Complements
