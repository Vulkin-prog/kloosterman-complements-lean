module

public import KloostermanComplements.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Size and exact invariances of the combined displacement -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles

variable {p d r : ℕ} {R : ℝ} {a x : Point}

theorem square_nonneg (ha : a ∈ square R) : 0 ≤ R := (abs_nonneg _).trans (mem_square.mp ha).1

theorem square_mono {T : ℝ} (h : R ≤ T) : square R ⊆ square T := by
  intro u hu
  rw [mem_square] at hu ⊢
  exact ⟨hu.1.trans h, hu.2.trans h⟩

theorem perp_square (ha : a ∈ square R) : perp a ∈ square R := by
  rw [mem_square] at ha ⊢
  simpa only [perp, Int.cast_neg, abs_neg] using And.intro ha.2 ha.1

theorem mul_square (ha : a ∈ square R) (n : ℤ) :
    n • a ∈ square (|(n:ℝ)| * R) := by
  rw [mem_square] at ha ⊢
  simpa [abs_mul] using And.intro (mul_le_mul_of_nonneg_left ha.1 (abs_nonneg (n:ℝ)))
    (mul_le_mul_of_nonneg_left ha.2 (abs_nonneg (n:ℝ)))

theorem sum_square {ι : Type*} (s : Finset ι) (f : ι → Point)
    (hf : ∀ i ∈ s, f i ∈ square R) :
    ∑ i ∈ s, f i ∈ square (s.card * R) := by
  have H (g : ι → ℝ) (hg : ∀ i ∈ s, |g i| ≤ R) : |∑ i ∈ s, g i| ≤ s.card * R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => |g i|) R hg
  rw [mem_square, Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Int.cast_sum]
  exact ⟨H _ (fun i hi => (mem_square.mp (hf i hi)).1),
    H _ (fun i hi => (mem_square.mp (hf i hi)).2)⟩

variable [Fact p.Prime]

theorem stride_bound (d : ℕ) (u : Residue p) (ha : a ∈ square R) (t : ZMod p) :
    stride d u a t ∈ square ((p:ℝ)*(d*R)) := by
  let c := t / ((d:ZMod p) * det (red p a) u)
  have he := mul_square (mul_square (perp_square ha) (d:ℤ)) (c.val:ℤ)
  simp only [Int.cast_natCast, Nat.abs_cast] at he
  have ht : (c.val:ℝ) ≤ p := by exact_mod_cast c.val_lt.le
  exact square_mono (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (Nat.cast_nonneg _) (square_nonneg ha))) he

def walk (d : ℕ) (U : Fin r → Residue p) (A : Fin r → Point) (t : Fin r → ZMod p) : Point :=
  ∑ i, stride d (U i) (A i) (t i)

theorem walk_period (d : ℕ) (U : Fin r → Residue p) (A : Fin r → Point)
    (t : Fin r → ZMod p) : red d (walk d U A t) = 0 := by
  simp only [walk,red_sum,stride_period,sum_const_zero]

theorem walk_size (d : ℕ) (U : Fin r → Residue p) {A : Fin r → Point}
    (hA : ∀ i, A i ∈ square R) (t : Fin r → ZMod p) :
    walk d U A t ∈ square (r * ((p:ℝ)*(d*R))) := by
  simpa only [walk,card_univ,Fintype.card_fin] using
    sum_square univ (fun i => stride d (U i) (A i) (t i)) (fun i _ => stride_bound d _ (hA i) _)

theorem walk_missing (d : ℕ) (U : Fin r → Residue p) (A : Fin r → Point)
    (t : Fin r → ZMod p) (i : Fin r) (z : ZMod p) :
    dot (A i) (x + walk d U A (Function.update t i z)) = dot (A i) (x + walk d U A t) := by
  rw [dot_add, dot_add, walk, walk, dot_sum, dot_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [stride_fixed, stride_fixed]
  · rw [Function.update_of_ne h]

end Plane

end
end
end Complements
