module

public import KloostermanComplements.CyclicTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Centred representatives of circular windows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p]
variable {u v w b : ℝ} {a : ℤ} {ξ η : ZMod p}

def frac (ξ : ZMod p) := (ξ.val:ℝ)/p

theorem mod_div (a : ℤ) : Near (frac (a:ZMod p) - (a:ℝ)/p) 0 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a ((a:ZMod p).val:ℤ) p).mp (by simp)
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,abs_nonpos_iff.mpr ?_⟩
  have he := congrArg (fun z : ℤ => (z:ℝ)) hk
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul] at he
  unfold frac
  field_simp
  linarith

theorem mod_repr (a : ℤ) (he : (a:ZMod p) = ξ) : Near (frac ξ - (a:ℝ)/p) 0 :=
  he ▸ mod_div (p := p) a

theorem mod_add (ξ η : ZMod p) : Near (frac (ξ+η) - (frac ξ+frac η)) 0 := by
  have he := mod_repr ((ξ.val:ℤ)+η.val) (ξ := ξ+η) (by simp)
  simpa only [Int.cast_add,Int.cast_natCast,add_div,frac] using he

theorem mod_sub (ξ η : ZMod p) : Near (frac (ξ-η) - (frac ξ-frac η)) 0 := by
  have he := mod_repr ((ξ.val:ℤ)-η.val) (ξ := ξ-η) (by simp)
  simpa only [Int.cast_sub,Int.cast_natCast,sub_div,frac] using he

theorem mod_mul (a : ℤ) (ξ : ZMod p) : Near (frac ((a:ZMod p)*ξ) - a*frac ξ) 0 := by
  have he := mod_repr (a*(ξ.val:ℤ)) (ξ := (a:ZMod p)*ξ) (by simp)
  simpa only [Int.cast_mul,Int.cast_natCast,mul_div_assoc,frac] using he

theorem swap_near (h : Near (u-v) 0) : Near u w ↔ Near v w :=
  ⟨fun hu => (hu.sub h).change (by ring) (by simp),
    fun hv => (hv.add h).change (by ring) (by simp)⟩

theorem move_near (h : Near (u-v) 0) (b : ℝ) : Near (u-b) w ↔ Near (v-b) w :=
  swap_near (h.change (by ring) le_rfl)

def centered (ξ : ZMod p) (b : ℝ) : ℤ := ξ.val - (p:ℤ)*round (frac ξ-b)

theorem centered_cast (ξ : ZMod p) (b : ℝ) : (centered ξ b:ZMod p) = ξ := by
  simp [centered]

theorem centered_bound (hn : Near (frac ξ-b) w) :
    |(centered ξ b:ℝ)-b*p| ≤ w*p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ht := mul_le_mul_of_nonneg_right (near_iff.mp hn) hp.le
  unfold distZ at ht
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  unfold centered frac
  push_cast
  field_simp
  ring

theorem lift_small (hn : Near (frac ξ) w) :
    ∃ k : ℤ, (k:ZMod p) = ξ ∧ |(k:ℝ)| ≤ w*p := by
  refine ⟨_,centered_cast ξ 0,?_⟩
  simpa using centered_bound (b := 0) (w := w) (ξ := ξ) (by simpa using hn)

theorem wave_frac (ξ : ZMod p) (a : ℤ) : wave ξ (a:ZMod p) = additive (a*frac ξ) := by
  have he := Plane.additive_iff_char (d := p) (a*ξ.val)
  simpa only [wave,frac,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    mul_div_assoc] using he

end Spectrum

end
end
end Complements
