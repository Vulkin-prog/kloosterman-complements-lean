module

public import KloostermanComplements.Admissible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A joint range for the saving, the window, the period and the frequency -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {r : ℕ} {σ κ h b : ℝ}

/-- The implied constant is uniform in the period, determinant, frequency,
domain, residue rule, observing functional, forms and weights. -/
def PowerBound (r : ℕ) (h b σ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} [NeZero d] (F : Data d r) {Y : ℝ} {s : Finset Point},
    1 ≤ Y → (d:ℝ) ≤ Y^b → F.k*F.D ≠ 0 → |((F.k*F.D:ℤ):ℝ)| ≤ Y^(2-κ) →
    (∀ i, size (F.l i) ≤ Y^(1/12:ℝ)) → (∀ i, F.l i ≠ 0) →
    Filled s → s ⊆ square (2*Y^(1+h)) →
    (∀ v ∈ visible s, Observed (Y^(1-h)) (F.o v) v) →
    ‖∑ v ∈ visible s, F.term v‖ ≤ C * Y^(2-σ)

theorem power_range (hr : 0 < r) (hb : 0 ≤ b) (hb' : b ≤ 1/12) (hh : 0 ≤ h)
    (hh' : h ≤ 1/12) (hs : 0 < σ) (hk : σ+4*h < κ)
    (hg : 2*(2+invOrder r)*(2*h+σ) < invOrder r*(11/12+h-b)) :
    PowerBound r h b σ κ := by
  obtain ⟨E,rfl,rfl,rfl,rfl⟩ := Scales.attainable hr hb hb' hh hh' hs hk hg
  refine ⟨Scales.cost E.n r,Scales.cost_pos _ _,?_⟩
  intro d _ F Y s
  exact E.weighted F hr

/-- At the period and relative width of Proposition 2.1, the admissible
saving approaches 40/(216·4^r+105) from below. -/
theorem column_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*(216+105*invOrder r) < 40*invOrder r) (hk : 5*σ/4 < κ) :
    PowerBound r (σ/16) (1/12) σ κ := by
  have H := invOrder_le hr
  have H' := mul_pos hs (invOrder_pos r)
  apply power_range hr (by norm_num) (by norm_num) (by positivity)
    (by linarith) hs (by linarith)
  linarith

/-- With d=1 and a fixed box, the saving approaches 11/(24·(2·4^r+1)). -/
theorem inverse_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*24*(2+invOrder r) < 11*invOrder r) (hk : σ < κ) :
    PowerBound r 0 0 σ κ := by
  apply power_range hr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs (by linarith)
  linarith

def columnGain (r : ℕ) := 4*invOrder r/25
def inverseGain (r : ℕ) := invOrder r/5

theorem column_gain (hr : 0 < r) :
    PowerBound r (columnGain r/16) (1/12) (columnGain r) (41*invOrder r/200) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  unfold columnGain
  exact column_range hr (by positivity) (by linarith) (by linarith)

theorem inverse_gain (hr : 0 < r) :
    PowerBound r 0 0 (inverseGain r) (13*invOrder r/64) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  unfold inverseGain
  exact inverse_range hr (by positivity) (by linarith) (by linarith)

theorem column_original (hr : 0 < r) :
    PowerBound r (rho r/16) (1/12) (rho r) (5*rho r/2) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  rw [rho_eq]
  exact column_range hr (by positivity) (by linarith) (by linarith)

theorem inverse_original (hr : 0 < r) :
    PowerBound r 0 0 (rho r) (5*rho r/2) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  rw [rho_eq]
  exact inverse_range hr (by positivity) (by linarith) (by linarith)

end Plane

end
end
end Complements
