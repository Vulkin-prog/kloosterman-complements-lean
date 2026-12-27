module

public import KloostermanComplements.Tetrahedron
public import KloostermanComplements.HorizontalModes
public import KloostermanComplements.ArcSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row support and squared Fourier weights on a tetrahedron -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}

def height (m : ZMod h) : ℤ := m.val

def Localized (M N S : ℝ) (V : Cylinder h p → ℂ) :=
  ∀ m ξ, row V m ξ ≠ 0 → height m ∈ dyad M ∧ window N S (height m) ξ

def live (V : Cylinder h p → ℂ) (m : Tet (ZMod h)) (A : Tet (ZMod p)) :=
  row V m.1.1 A.1.1 ≠ 0 ∧ row V m.1.2 A.1.2 ≠ 0 ∧
  row V m.2.1 A.2.1 ≠ 0 ∧ row V m.2.2 A.2.2 ≠ 0

def amp (V : Cylinder h p → ℂ) (m : Tet (ZMod h)) (A : Tet (ZMod p)) :=
  row V m.1.1 A.1.1 * star (row V m.1.2 A.1.2) *
  star (row V m.2.1 A.2.1) * star (row V m.2.2 A.2.2)

def wt (V : Cylinder h p → ℂ) (m : ZMod h) (ξ : ZMod p) := ‖row V m ξ‖^2

omit [NeZero h] in
theorem wt_nn (V : Cylinder h p → ℂ) (m : ZMod h) (ξ : ZMod p) : 0 ≤ wt V m ξ := sq_nonneg _

omit [NeZero h] in
theorem amp_sq (V : Cylinder h p → ℂ) (m : Tet (ZMod h)) (A : Tet (ZMod p)) :
    ‖amp V m A‖^2 = wt V m.1.1 A.1.1 * wt V m.1.2 A.1.2 *
      wt V m.2.1 A.2.1 * wt V m.2.2 A.2.2 := by
  simp only [amp,wt,norm_mul,norm_star,mul_pow]

omit [NeZero h] in
theorem amp_live : amp V m A ≠ 0 ↔ live V m A := by
  simp only [amp,live,mul_ne_zero_iff,star_ne_zero,and_assoc]

omit [NeZero h] in
theorem amp_mass (hv : UnitBound V) (m : Tet (ZMod h)) :
    ∑ A, ‖amp V m A‖^2 ≤ 1 := by
  have hn (a : ZMod h) : 0 ≤ ∑ ξ, wt V a ξ := sum_nonneg fun _ _ => wt_nn _ _ _
  have hm (a : ZMod h) : ∑ ξ, wt V a ξ ≤ 1 := row_mass hv a
  simp_rw [amp_sq]
  rw [← four_expand (wt V m.1.1) (wt V m.1.2) (wt V m.2.1) (wt V m.2.2)]
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)) (hm _)).trans
    ((mul_le_of_le_one_right (mul_nonneg (hn _) (hn _)) (hm _)).trans
      ((mul_le_of_le_one_right (hn _) (hm _)).trans (hm _)))

def compatible (r s t : ℝ) (q k l : ℤ) (A B : Tet (ZMod p)) :=
  charge A = charge B ∧ Near (q*frac (first A B)) (2*r) ∧
    Near (k*frac (second A B)) (2*s) ∧ Near (l*frac (third A B)) (2*t)

omit [NeZero p] in
theorem compatible.flip (hh : compatible r s t q k l A B) : compatible r s t q k l B A := by
  unfold compatible
  rw [first_swap hh.1.symm,second_swap hh.1.symm,third_swap hh.1.symm]
  exact ⟨hh.1.symm,hh.2⟩

def links (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (r s t : ℝ) (q k l : ℤ) :=
  univ.filter fun z : Tet (ZMod p) × Tet (ZMod p) =>
    live V m z.1 ∧ live V n z.2 ∧ compatible r s t q k l z.1 z.2

omit [NeZero h] in
theorem mem_links : (A,B) ∈ links V m n r s t q k l ↔
    live V m A ∧ live V n B ∧ compatible r s t q k l A B := by
  simp only [links,mem_filter,mem_univ,true_and]

end Spectrum

end
end
end Complements
