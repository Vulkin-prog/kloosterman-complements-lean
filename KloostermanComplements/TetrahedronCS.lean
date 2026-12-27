module

public import KloostermanComplements.ArcCompletion
public import KloostermanComplements.DrawCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy on the graph of extendible frequency tetrahedra -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι J : Type*} [Fintype J] [DecidableEq J]

theorem sparse_cs (s : Finset ι) (f g : ι → J) (F G : J → ℝ)
    {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i, ((s.filter fun z => f z = i).card:ℝ) ≤ C)
    (hg : ∀ j, ((s.filter fun z => g z = j).card:ℝ) ≤ C)
    (ht : ∑ j, (G j)^2 ≤ 1) :
    ∑ i ∈ s, F (f i)*G (g i) ≤ C*√(∑ j ∈ s.image f, (F j)^2) := by
  have ha := weighted_fiber (fun _ hi => mem_image_of_mem f hi)
    (fun z => (F z)^2) (fun _ => sq_nonneg _) (fun i _ => hf i)
  have hb := weighted_fiber (s := s) (f := g) (fun _ _ => mem_univ _)
    (fun z => (G z)^2) (fun _ => sq_nonneg _) (fun j _ => hg j)
  have hd := hb.trans (mul_le_of_le_one_right hc ht)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (sum_mul_sq_le_sq_mul_sq s (fun i => F (f i)) (fun i => G (g i))).trans
    ((mul_le_mul ha hd (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}

def volume (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (r s t : ℝ) (q k l : ℤ) :=
  ∑ A ∈ (links V m n r s t q k l).image Prod.fst, ‖amp V m A‖^2

def joined (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (r s t : ℝ) (q k l : ℤ) :=
  ∑ z ∈ links V m n r s t q k l, ‖amp V m z.1‖ * ‖amp V n z.2‖

omit [NeZero h] in
theorem volume_nn (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (r s t : ℝ) (q k l : ℤ) :
    0 ≤ volume V m n r s t q k l := sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero h] in
theorem joined_nn (V : Cylinder h p → ℂ) (m n : Tet (ZMod h)) (r s t : ℝ) (q k l : ℤ) :
    0 ≤ joined V m n r s t q k l :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

omit [NeZero h] in
theorem tetra_cs (hd : Faces p M N S C r s t q k l) (hv : Localized M N S V)
    (hu : UnitBound V) (m n : Tet (ZMod h)) :
    joined V m n r s t q k l ≤ cost C S q k l * √(volume V m n r s t q k l) :=
  sparse_cs _ Prod.fst Prod.snd (fun A => ‖amp V m A‖) (fun B => ‖amp V n B‖) hd.nn
    (degree_front hd hv m n) (degree_back hd hv m n) (amp_mass hu n)

end Spectrum

end
end
end Complements
