module

public import KloostermanComplements.FourierWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common integer shift for the two factors in a nonzero product -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

variable {q r l d : ℕ} [NeZero q] [NeZero r] [NeZero l] [NeZero d]
  {V : ZMod q → ℂ} {W : ZMod r → ℂ} {F G : ZMod p → ℂ}
  {R S : ℝ} {a₁ a₂ : ℤ}

def jump (F : ZMod p → ℂ) := ∑ x, ‖F (x+1)-F x‖

structure Short (K : ℝ) (F : ZMod p → ℂ) : Prop where
  unit : Shifts.UnitBound F
  support : ∀ x, F x ≠ 0 → 2*x.val < p
  variation : jump F ≤ K

def representative (z : ZMod p) : ℤ :=
  if 2*z.val < p then z.val else (z.val:ℤ)-p

theorem no_wrap {x z : ZMod p} (hx : 2*x.val < p) (hz : 2*(x+z).val < p) :
    ((x+z).val:ℤ) = (x.val:ℤ) + representative z := by
  unfold representative
  rcases lt_or_ge (x.val+z.val) p with h|h
  · have := ZMod.val_add_of_lt h
    split <;> omega
  have := ZMod.val_add_val_of_le h
  split <;> omega

def cross (F G : ZMod p → ℂ) (z x : ZMod p) := F (x+z)*star (G x)

omit [NeZero p] in
theorem cross_unit (hf : Shifts.UnitBound F) (hg : Shifts.UnitBound G)
    (z : ZMod p) : Shifts.UnitBound (cross F G z) := by
  intro x
  rw [cross,norm_mul,norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)

theorem jump_pair (hf : Shifts.UnitBound F) (hg : Shifts.UnitBound G) (z : ZMod p) :
    jump (cross F G z) ≤ jump F + jump G := by
  have he : jump F = ∑ x, ‖F (x+z+1)-F (x+z)‖ :=
    (Fintype.sum_equiv (Equiv.addRight z) _ (fun x => ‖F (x+1)-F x‖) fun x => rfl).symm
  rw [he,jump,jump,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hi : cross F G z (x+1) - cross F G z x =
      (F (x+z+1)-F (x+z))*star (G (x+1)) + F (x+z)*star (G (x+1)-G x) := by
    rw [cross,cross,star_sub,add_right_comm x 1 z]
    ring
  rw [hi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hg _))
    (mul_le_of_le_one_left (norm_nonneg _) (hf _))

theorem cross_window (hf : Short K F) (hg : Short K G) (z : ZMod p) :
    Window p (2+2*K) (fun n => cross F G z n) := by
  have hi := cross_unit hf.unit hg.unit z
  refine ⟨fun i _ => hi i,?_⟩
  have he (V : ZMod p → ℂ) :
      ∑ i ∈ range p, ‖V (↑(i+1:ℕ))-V i‖ = jump V := by
    rw [← Plane.Columns.Grid.val_sum (T := p)]
    simp only [jump,Nat.cast_succ,ZMod.natCast_zmod_val]
  rw [variation,he]
  have hl := (jump_pair hf.unit hg.unit z).trans (add_le_add hf.variation hg.variation)
  linarith [hi (0:ℕ),hi (p:ℕ)]

def masked (F : ZMod p → ℂ) (V : ZMod q → ℂ) (x : ZMod p) := F x * V x.val

omit [NeZero q] [NeZero r] in
theorem mask_pair (hf : Short K F) (hg : Short K G) (V : ZMod q → ℂ) (W : ZMod r → ℂ)
    (z : ZMod p) :
    cross (masked F V) (masked G W) z = fun x : ZMod p =>
      cross F G z (x.val:ZMod p) * (V ((x.val:ZMod q)+representative z) * star (W x.val)) := by
  funext x
  rw [ZMod.natCast_zmod_val,cross,cross,masked,masked,star_mul]
  by_cases hu : F (x+z) = 0
  · simp [hu]
  by_cases hv : G x = 0
  · simp [hv]
  have he := no_wrap (hg.support x hv) (hf.support (x+z) hu)
  have hc : ((x+z).val:ZMod q) = (x.val:ZMod q) + representative z := by
    simpa only [Int.cast_add,Int.cast_natCast] using congrArg (fun i : ℤ => (i:ZMod q)) he
  rw [hc]
  ring

theorem masked_bound (hf : Short K F) (hg : Short K G) (hk : 0 ≤ K)
    (hV : ∀ η, ‖ft V η‖ ≤ R/q) (hW : ∀ η, ‖ft W η‖ ≤ S/r)
    (z ξ : ZMod p) :
    ‖ft (cross (masked F V) (masked G W) z) ξ‖ ≤
      2*(R*S)*band (Nat.lcm q r) (2+2*K) ξ := by
  rw [mask_pair hf hg]
  exact common_period (cross_window hf hg z) (by linarith) hV hW (representative z) ξ

end Peaks

end
end
end Complements
