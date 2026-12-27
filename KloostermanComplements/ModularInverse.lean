module

public import KloostermanComplements.ColumnBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.1 on an arbitrary convex part of the dyadic box -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {r : ℕ} {Y σ κ : ℝ} {Ω : Set (ℝ × ℝ)} {v : Point}

def window (Y : ℝ) (Ω : Set (ℝ × ℝ)) :=
  (square (2*Y)).filter fun v =>
    realPt v ∈ Ω ∩ (Set.Ioc Y (2*Y) ×ˢ Set.Ioc Y (2*Y))

theorem window_filled (Y : ℝ) (hc : Convex ℝ Ω) : Filled (window Y Ω) := by
  have hu := hc.inter ((convex_Ioc Y (2*Y)).prod (convex_Ioc Y (2*Y)))
  intro x hx y hy a b ha hb hab z hz
  obtain ⟨hl,hx⟩ := mem_filter.mp hx
  obtain ⟨hr,hy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨square_filled _ hl hr a b ha hb hab z hz,
    hz.symm ▸ hu hx hy ha hb hab⟩

theorem mem_window (hy : 0 ≤ Y) :
    v ∈ window Y Ω ↔ realPt v ∈ Ω ∧
      (Y < (v.1:ℝ) ∧ (v.1:ℝ) ≤ 2*Y) ∧ (Y < (v.2:ℝ) ∧ (v.2:ℝ) ≤ 2*Y) := by
  rw [window,mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨mem_square.mpr ?_,h⟩⟩
  rw [abs_of_pos (hy.trans_lt h.2.1.1),abs_of_pos (hy.trans_lt h.2.2.1)]
  exact ⟨h.2.1.2,h.2.2.2⟩

theorem mem_pairs (hy : 1 ≤ Y) :
    v ∈ visible (window Y Ω) ↔
      (realPt v ∈ Ω ∧ (Y < (v.1:ℝ) ∧ (v.1:ℝ) ≤ 2*Y) ∧
        (Y < (v.2:ℝ) ∧ (v.2:ℝ) ≤ 2*Y)) ∧ v.1.gcd v.2 = 1 := by
  rw [mem_visible,mem_window (by linarith : 0 ≤ Y),primitive,Int.isCoprime_iff_gcd_eq_one]

/-- A concrete choice, without an inverse-existence assumption. -/
def inverse (v : Point) := Int.gcdA v.2 v.1

theorem inverse_valid (hv : primitive v) : v.2 * inverse v ≡ 1 [ZMOD v.1] := by
  have he := Int.gcd_eq_gcd_ab v.2 v.1
  rw [Int.gcd_comm,Int.isCoprime_iff_gcd_eq_one.mp hv,Nat.cast_one] at he
  rw [Int.modEq_iff_dvd,inverse]
  exact ⟨v.2.gcdB v.1,by linarith⟩

def inverseLift (u : Point → ℤ) (v : Point) :=
  (u v,(v.2*u v-1)/v.1)

theorem inverse_det {u : Point → ℤ} (h : v.2*u v ≡ 1 [ZMOD v.1]) :
    det v (inverseLift u v) = -1 := by
  have he := Int.modEq_iff_dvd.mp h.symm
  simp only [det,inverseLift,Int.mul_ediv_cancel' he]
  ring

def InverseBound (r : ℕ) (σ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (k : ℤ)
    (l : Fin r → Point) (f : Fin r → ℤ → ℂ) (Ω : Set (ℝ × ℝ)) (u : Point → ℤ),
    1 ≤ Y → 1 ≤ |k| → |(k:ℝ)| ≤ Y^(2-κ) →
    (∀ i, l i ≠ 0) → (∀ i, size (l i) ≤ Y^(1/12:ℝ)) → small f → Convex ℝ Ω →
    (∀ v ∈ visible (window Y Ω), v.2*u v ≡ 1 [ZMOD v.1]) →
    ‖∑ v ∈ visible (window Y Ω),
      additive ((k:ℝ) * (u v:ℝ) / v.1) * factor l f v‖ ≤ C * Y^(2-σ)

theorem PowerBound.inverses (H : PowerBound r 0 0 σ κ) : InverseBound r σ κ := by
  obtain ⟨C,hC,H⟩ := H.columns
  refine ⟨C,hC,?_⟩
  intro Y k l f Ω u hy hk hk' h₀ hu hf hc hv
  let t (v : Point) := (u v:ℝ)/v.1
  have he := H Y 1 k (-1) l f (fun _ => 1) (fun _ => 0) (inverseLift u) t
    (window Y Ω) hy (by simp) (by simpa) (by simpa) h₀ hu hf (by simp)
    (window_filled Y hc) (by
      simp only [Real.rpow_zero,one_mul]
      exact fun _ h => (mem_filter.mp h).1)
    (fun v h => ⟨inverse_det (hv v h),Subsingleton.elim _ _⟩)
    (fun v h => by
      have hh := ((mem_window (show 0 ≤ Y by linarith)).mp (mem_visible.mp h).1).2.1.1
      refine Or.inl ⟨?_,rfl⟩
      rw [Real.rpow_zero,div_one]
      exact hh.le.trans (le_abs_self _))
  simpa only [Nat.cast_one,div_one,one_mul,t,← mul_div_assoc] using he

/-- Theorem 1.1, for any choice of representatives, including `inverse`. -/
theorem theorem_1_1 (hr : 0 < r) : InverseBound r (rho r) (5*rho r/2) :=
  (inverse_original hr).inverses

theorem theorem_1_1_stronger (hr : 0 < r) :
    InverseBound r (inverseGain r) (13*invOrder r/64) :=
  (inverse_gain hr).inverses

theorem theorem_1_1_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*24*(2+invOrder r) < 11*invOrder r) (hk : σ < κ) :
    InverseBound r σ κ := (inverse_range hr hs hσ hk).inverses

end Plane

end
end
end Complements
