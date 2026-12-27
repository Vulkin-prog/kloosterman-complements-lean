module

public import KloostermanComplements.CellError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging compatible residues before taking the constant term -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {d p h : ℕ} {D : ℤ} {β : Residue d} {g : Residue d → Residue d → ℂ}
  {v : Point} {Q : Quad p}

def allowed [NeZero d] (D : ℤ) (a : Residue d) : Finset (Residue d) :=
  univ.filter fun β => compatible D β a

def effective (D : ℤ) (g : Residue d → Residue d → ℂ) (β a : Residue d) :=
  if compatible D β a then g a β else 0

def average [NeZero d] (D : ℤ) (g : Residue d → Residue d → ℂ) (a : Residue d) : ℂ :=
  if ∃ v, primitive v ∧ red d v = a then (∑ β, effective D g β a)/(d:ℂ) else 0

def signal (Q : Quad p) (D : ℤ) (g : Residue d → Residue d → ℂ) (β : Residue d) (v : Point) :=
  effective D g β (red d v) * Q.weight v

def unit (g : Residue d → Residue d → ℂ) := ∀ a β, ‖g a β‖ ≤ 1

theorem unit.effective_le (hg : unit g) (D : ℤ) (β a : Residue d) :
    ‖effective D g β a‖ ≤ 1 := by unfold effective;split;exact hg _ _;simp

theorem unit.signal_le (hg : unit g) (Q : Quad p) (D : ℤ) (β : Residue d) (v : Point) :
    ‖signal Q D g β v‖ ≤ 1 := by
  rw [signal,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg.effective_le _ _ _)).trans (Q.bound v)

variable [NeZero d]

theorem allowed_card (hv : primitive v) (D : ℤ) :
    (allowed D (red d v)).card ≤ d := by
  obtain ⟨w,hw⟩ := hv.complete D
  let f (z : ZMod d) := shift (red d w) (red d v) z
  refine le_trans (b := (univ : Finset (ZMod d)).card) ?_ (by simp [ZMod.card])
  refine card_le_card_of_surjOn f ?_
  intro a ha
  obtain ⟨y,hy,hy'⟩ := residue_lift hv (D := D) (a := a) (mem_filter.mp ha).2
  have hw₁ : liftAt v w D 1 w := ⟨hw,Int.ModEq.refl _,Int.ModEq.refl _⟩
  have hy₁ : liftAt v w D 1 y := ⟨hy,by simp [Int.ModEq],by simp [Int.ModEq]⟩
  obtain ⟨z,rfl⟩ := lift_progression hv hw₁ hy₁
  exact ⟨z,mem_univ _,by rw [← hy'];ext <;> simp [f,shift,red]⟩

theorem unit.average_le (hg : unit g) (D : ℤ) (a : Residue d) :
    ‖average D g a‖ ≤ 1 := by
  rw [average]
  split
  · next ha =>
    obtain ⟨v,hv,rfl⟩ := ha
    rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast NeZero.pos d : (0:ℝ) < d)]
    simp only [effective,← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    have hc := sum_le_card_nsmul (allowed D (red d v)) (fun b => ‖g (red d v) b‖) 1
      (fun b _ => hg _ b)
    rw [nsmul_eq_mul,mul_one] at hc
    exact hc.trans (Nat.cast_le.mpr (allowed_card hv D))
  · simp

theorem signal_sum (Q : Quad p) (D : ℤ) (g : Residue d → Residue d → ℂ) (hv : primitive v) :
    ∑ β, signal Q D g β v = d * (average D g (red d v) * Q.weight v) := by
  have he : ∃ w, primitive w ∧ red d w = red d v := ⟨v,hv,rfl⟩
  simp only [signal,← sum_mul,average,ite_eq_left he,← mul_assoc]
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d:ℂ) ≠ 0)]

end Columns

end Plane

end
end
end Complements
