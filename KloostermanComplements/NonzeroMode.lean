module

public import KloostermanComplements.RoutedColumns
public import KloostermanComplements.ConstantMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous use of Proposition 2.1 for the weighted interior and the unweighted boundary -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

variable {S L R Y B : ℝ} {M n d T p : ℕ} {D : ℤ} {s : Finset Point}

def separated (L : ℝ) (s : Finset Point) := ∀ v ∈ s, L ≤ size v

theorem separated.subset {t : Finset Point} (h : separated L s) (ht : t ⊆ s) :
    separated L t := fun v hv => h v (ht hv)

theorem separated.nonzero (h : separated L s) (hl : 0 < L) (v : Point) (hv : v ∈ s) :
    v ≠ 0 := by
  intro he
  subst v
  simpa [size] using hl.trans_le (h _ hv)

def controls (S L R B : ℝ) (T d : ℕ) (D : ℤ) :=
  ∀ (β : Residue d) (U : Route D β) (g : Residue d → ℂ) (l : Fin 4 → Point)
    (f : Fin 4 → ℤ → ℂ) (s : Finset Point), (∀ a, ‖g a‖ ≤ 1) →
    (∀ i, l i ≠ 0) → (∀ i, size (l i) ≤ R) → small f →
    Filled s → s ⊆ square S → separated L s →
    Modes (visible s) U.x (fun v => g (red d v) * factor l f v) T B

theorem nonzero_uniform :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Y S L R : ℝ} {d T : ℕ} [NeZero d] {D : ℤ},
    1 ≤ Y → S ≤ 2*(Y^(rho 4/16)*Y) → Y/Y^(rho 4/16) ≤ L →
    R ≤ Y^(1/12:ℝ) → (d:ℝ) ≤ Y^(1/12:ℝ) → D ≠ 0 →
    (T:ℝ)*|(D:ℝ)| ≤ Y^(2-5*rho 4/2) →
    controls S L R (C * Y^(2-rho 4)) T d D := by
  obtain ⟨C,hC,H⟩ := proposition_2_1 (r := 4) (by decide)
  refine ⟨C,hC,?_⟩
  intro Y S L R d T _ D hy hs hl hr hd hD ht β U g l f s hg hn hu hf he hi hv k hk hk'
  have hu' : s ⊆ square (2*(Y^(rho 4/16)*Y)) :=
    fun _ h => size_le.mp ((size_le.mpr (hi h)).trans hs)
  have ht' : |((k*D:ℤ):ℝ)| ≤ Y^(2-5*rho 4/2) := by
    rw [Int.cast_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hk'.le (abs_nonneg _)).trans ht
  have H' := H Y d k D l f g (completeRule D (fun _ => β)) U.w
    (fun v => position v v (U.w v)) s hy hd (Int.one_le_abs (mul_ne_zero hk hD)) ht' hn
    (fun i => (hu i).trans hr) hf hg he hu'
    (fun v h => U.valid v (mem_visible.mp h).2)
    (fun v h => Or.inr (Or.inr ⟨hl.trans (hv v (mem_visible.mp h).1),rfl⟩))
  convert H' using 2
  refine sum_congr rfl fun v _ => ?_
  rw [Route.x,level,show (k:ℝ)*(position v v (U.w v)/d) =
    (k:ℝ)/d*position v v (U.w v) by ring]
  ring

variable [NeZero T] {β : Residue d} {U : Route D β}

theorem controls.boundary (h : controls S L R B T d D) (hb : 0 ≤ B)
    {Q : Quad p} (hq : Q.Proper R) (he : Filled s) (hs : s ⊆ square S)
    (hv : separated L s) (U : Route D β) (t : ZMod T) :
    ∑ v ∈ visible s, kernel t (U.x v) ≤ (s.card:ℝ)/T + B := by
  have hm := h β U (fun _ => 1) Q.nums (fun _ _ => 1) s (by simp)
    hq.nonzero hq.numerators (by simp [small]) he hs hv
  have hh : Modes (visible s) U.x (fun _ => 1) T B := by simpa [factor] using hm
  exact (hh.count hb t).trans (add_le_add_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)) _)

variable [Fact p.Prime] [NeZero d]

theorem controls.interior (h : controls S L R B T d D) (hb : 0 ≤ B)
    {Q : Quad p} (hq : Q.Proper R) (hs : 1 ≤ S) (hl : 0 < L)
    (hc : 4*R*S ≤ M) (hr : Region S M n s) (hv : separated L s) (U : Route D β)
    {g : Residue d → ℂ} (hg : ∀ a, ‖g a‖ ≤ 1) {A : ℝ} (ha : 0 < A) (t : ZMod T) :
    ‖∑ v ∈ visible s, (g (red d v) * Q.weight v) * (kernel t (U.x v):ℂ)‖ ≤
      budget Q S A M n d / T + B := by
  have hm := h β U g Q.nums Q.weights s hg hq.nonzero hq.numerators Q.small
    hr.filled hr.inside hv
  exact hm.weighted hb t (Q.constant hq hs hc hr (hv.nonzero hl) hg ha)

end Columns

end Plane

end
end
end Complements
