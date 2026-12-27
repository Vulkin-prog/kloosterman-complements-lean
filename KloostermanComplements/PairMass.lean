module

public import KloostermanComplements.PacketCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for all regular differences with each large frequency counted once -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
variable {W : ZMod p → ℂ}

def narrow (N S b : ℝ) (m : ℤ) (W : ZMod p → ℂ) :=
  ∀ α, ft W α ≠ 0 → Near (m*frac α-b) (2*(S/N))

def windowed (N S b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) (m : ℤ) :=
  tubeRow g θ (S/N) (fun _ => b) id m

theorem windowed_support (hw : Width p (S/N)) (b : ℝ) (g : ZMod p → ℂ)
    (θ : ZMod p) (m : ℤ) : narrow N S b m (windowed N S b g θ m) :=
  fun _ ha => (project_support hw ha).1

theorem windowed_unit (hw : Width p (S/N)) (hg : UnitBound g) (b : ℝ) (θ : ZMod p) (m : ℤ) :
    UnitBound (windowed N S b g θ m) := tubeRow_unit hw hg θ _ _ m

theorem narrow.sub (hn : narrow N S b m W) (ha : ft W α ≠ 0) (hb : ft W β ≠ 0) :
    window N S m (α-β) :=
  (near_difference (hn _ ha) (hn _ hb)).change (by ring) (le_of_eq (by ring))

def arcs (p : ℕ) [NeZero p] (M N S Q : ℝ) :=
  univ.filter (regularArc M N S Q (p := p))

theorem mem_arcs : ξ ∈ arcs p M N S Q ↔ regularArc M N S Q ξ := by
  simp only [arcs,mem_filter,mem_univ,true_and]

theorem fixed_mass (hc : Cover M N S (B^4) Q) (hi : m ∈ dyad M)
    (hn : narrow N S b m W) (ha : ft W α ≠ 0)
    (hw : ∀ β, ‖ft W β‖ ≤ ‖ft (derivative g θ m) β‖) :
    ∑ ξ ∈ arcs p M N S Q, ‖ft W (α-ξ)‖^2 ≤ packetBill M N S B Q b g θ m := by
  refine le_trans ?_ (family_bound α)
  rw [← sum_filter_of_ne (p := fun ξ => ft W (α-ξ) ≠ 0)
    (fun ξ _ h hz => by simp [hz] at h)]
  refine sum_le_sum_of_injOn (fun ξ => α-ξ) (fun i _ j _ he => sub_right_inj.mp he) ?_
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw _) 2) (fun _ _ _ => sq_nonneg _)
  intro β hβ
  obtain ⟨ξ,hi',rfl⟩ := mem_image.mp hβ
  obtain ⟨hj,hk⟩ := mem_filter.mp hi'
  refine covered hc hi (hn _ ha) (hn.sub ha hk) ?_
  rw [sub_sub_cancel]
  exact mem_arcs.mp hj

def overlap (W : ZMod p → ℂ) (ξ : ZMod p) :=
  ∑ α, ‖ft W α‖^2*‖ft W (α-ξ)‖^2

theorem joint_mass (hc : Cover M N S (B^4) Q) (hi : m ∈ dyad M)
    (hn : narrow N S b m W) (hu : UnitBound W)
    (hw : ∀ β, ‖ft W β‖ ≤ ‖ft (derivative g θ m) β‖) :
    ∑ ξ ∈ arcs p M N S Q, overlap W ξ ≤ packetBill M N S B Q b g θ m := by
  unfold overlap
  rw [sum_comm]
  refine le_trans ?_ (mul_le_of_le_one_left bill_nn (mass hu))
  rw [sum_mul]
  refine sum_le_sum fun α _ => ?_
  rw [← mul_sum]
  by_cases ha : ft W α = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (fixed_mass hc hi hn ha hw) (sq_nonneg _)

theorem covered_row (hc : Cover M N S (B^4) Q) (hi : m ∈ dyad M)
    (hr : Width p (S/N)) (hg : UnitBound g) (b : ℝ) (θ : ZMod p) :
    ∑ ξ ∈ arcs p M N S Q, overlap (windowed N S b g θ m) ξ ≤
      packetBill M N S B Q b g θ m :=
  joint_mass hc hi (windowed_support hr b g θ m) (windowed_unit hr hg b θ m)
    (project_le hr b m (derivative g θ m))

end Products

end
end
end Complements
