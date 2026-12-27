module

public import KloostermanComplements.TentSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Circular cutoffs with arbitrary real centres -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Width (p : ℕ) (r : ℝ) : Prop where
  many : 10 ≤ r*p
  small : r ≤ 1/4

def order (p : ℕ) (r : ℝ) := ⌊3*r*p/2⌋₊

def center (p : ℕ) (b : ℝ) : ZMod p := (round (b*p):ℤ)

def mask {p : ℕ} (r b : ℝ) (ξ : ZMod p) :=
  tent (order p r) (ξ-center p b)

variable {p : ℕ} [NeZero p]
variable {r b : ℝ} {ξ : ZMod p}

theorem Width.pos (hw : Width p r) : 0 < r := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  exact pos_of_mul_pos_left (show 0 < r*p by linarith [hw.many]) hp.le

omit [NeZero p] in
theorem Width.op (hw : Width p r) : 0 < order p r :=
  Nat.floor_pos.mpr (by linarith [hw.many])

theorem Width.high (hw : Width p r) : (order p r:ℝ) ≤ 3*r*p/2 := by
  have := hw.pos
  exact Nat.floor_le (by positivity)

theorem Width.size (hw : Width p r) : order p r ≤ p := by
  have h : (0:ℝ) ≤ p := Nat.cast_nonneg _
  exact_mod_cast (show (order p r:ℝ) ≤ p by
    linarith [hw.high,mul_le_mul_of_nonneg_right hw.small h])

theorem Width.mass (hw : Width p r) : ∑ y : ZMod p, weight (order p r) y = 1 :=
  weight_mass hw.op hw.size

theorem center_error (p : ℕ) [NeZero p] (b : ℝ) :
    Near (frac (center p b)-b) (1/(2*p)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold center
  rw [move_near (mod_div (p := p) (round (b*p)))]
  apply Near.abs
  rw [div_sub' hp.ne',mul_comm (p:ℝ) b,abs_div,abs_of_pos hp,abs_sub_comm]
  exact ((div_le_div_of_nonneg_right (abs_sub_round _) hp.le).trans_eq (by ring))

theorem mask_lower (hw : Width p r) (hh : Near (frac ξ-b) r) : 1/6 ≤ mask r b ξ := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he : Near (frac (ξ-center p b)) (r+1/(2*p)) :=
    (swap_near (mod_sub ..)).mpr ((hh.sub (center_error p b)).change (by ring) le_rfl)
  obtain ⟨k,hk,hb⟩ := lift_small he
  refine tent_lower hw.op hk (hb.trans ?_)
  rw [add_mul,show 1/(2*(p:ℝ))*p = 1/2 by field_simp]
  unfold order
  linarith [hw.many,Nat.lt_floor_add_one (3*r*p/2)]

theorem mask_support (hw : Width p r) (hh : mask r b ξ ≠ 0) : Near (frac ξ-b) (2*r) := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  obtain ⟨k,hk,hb⟩ := tent_support hh
  have he : Near (frac ξ-frac (center p b)) (3*r/2) := by
    rw [← swap_near (mod_sub ..),swap_near (mod_repr k hk)]
    apply Near.abs
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (hb.trans hw.high).trans_eq (by ring)
  refine (he.add (center_error p b)).change (by ring) ?_
  have hi : 1/(2*(p:ℝ)) ≤ r/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [hw.many])
  linarith

omit [NeZero p] in
theorem mask_zero_center (r : ℝ) (ξ : ZMod p) :
    mask r 0 ξ = tent (order p r) ξ := by simp [mask,center]

omit [NeZero p] in
theorem mask_nn (r b : ℝ) (ξ : ZMod p) : 0 ≤ mask r b ξ := tent_nn _ _

end Spectrum

end
end
end Complements
