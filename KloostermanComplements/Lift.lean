module

public import KloostermanComplements.Seed
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Prescribed complements of primitive columns in Section 2 -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {v w w' β : ℤ × ℤ} {D d k : ℤ}

def liftAt (v β : ℤ × ℤ) (D d : ℤ) (w : ℤ × ℤ) : Prop :=
  det v w = D ∧ β.1 ≡ w.1 [ZMOD d] ∧ β.2 ≡ w.2 [ZMOD d]

theorem lift_exists (hv : IsCoprime v.1 v.2) (h : det v β ≡ D [ZMOD d]) :
    ∃ w, liftAt v β D d w := by
  obtain ⟨x,y,hxy⟩ := hv
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨shift β (-y,x) (d*z),?_,Int.modEq_iff_dvd.mpr ⟨-z*y,?_⟩,
    Int.modEq_iff_dvd.mpr ⟨z*x,?_⟩⟩
  · simp only [det,shift] at hz ⊢
    linear_combination d*z*hxy - hz
  · simp only [shift]; ring
  · simp only [shift]; ring

theorem lift_progression (hv : IsCoprime v.1 v.2) (h : liftAt v β D d w)
    (h' : liftAt v β D d w') :
    ∃ z : ℤ, w' = shift w v (d*z) := by
  obtain ⟨x,y,hxy⟩ := hv
  have he := h'.1.trans h.1.symm
  have hx := Int.modEq_iff_dvd.mp (h.2.1.symm.trans h'.2.1)
  have hy := Int.modEq_iff_dvd.mp (h.2.2.symm.trans h'.2.2)
  obtain ⟨z,hz⟩ := dvd_add (dvd_mul_of_dvd_right hx x) (dvd_mul_of_dvd_right hy y)
  refine ⟨z,?_⟩
  rw [← hz]
  unfold det at he
  apply Prod.ext
  · simp only [shift]
    linear_combination -(w'.1-w.1)*hxy - y*he
  · simp only [shift]
    linear_combination -(w'.2-w.2)*hxy + x*he

theorem lift_translate (h : liftAt v β D d w) (z : ℤ) :
    liftAt v β D d (shift w v (d*z)) := by
  refine ⟨(shift_det _ _ _).trans h.1,h.2.1.trans
    (Int.modEq_iff_dvd.mpr ⟨z*v.1,?_⟩),h.2.2.trans (Int.modEq_iff_dvd.mpr ⟨z*v.2,?_⟩)⟩ <;>
    simp only [shift] <;> ring

theorem lifts (hv : IsCoprime v.1 v.2) (h : det v β ≡ D [ZMOD d]) :
    ∃ w, ∀ w', liftAt v β D d w' ↔ ∃ z : ℤ, w' = shift w v (d*z) := by
  obtain ⟨w,hw⟩ := lift_exists hv h
  exact ⟨w,fun _ ↦ ⟨lift_progression hv hw,by rintro ⟨z,rfl⟩;exact lift_translate hw z⟩⟩

end
end
end Complements
