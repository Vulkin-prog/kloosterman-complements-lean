module

public import KloostermanComplements.PeriodProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dilation on the integers and Fourier expansion of the periodic part -/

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

def stretchIndex (l : ℕ) (x : ZMod d) : ZMod (l*d) := ((l*x.val:ℕ) : ZMod (l*d))

theorem stretchIndex_val (x : ZMod d) :
    (stretchIndex l x).val = l*x.val :=
  ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos _))

theorem stretchIndex_inj (l d : ℕ) [NeZero l] [NeZero d] :
    Function.Injective (stretchIndex l (d := d)) := by
  intro x y he
  apply ZMod.val_injective
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos l)
  rw [← stretchIndex_val,← stretchIndex_val,he]

def periodic (l : ℕ) (f : ZMod d → ℂ) (z : ZMod (l*d)) :=
  if l ∣ z.val then f ((z.val/l:ℕ):ZMod d) else 0

theorem periodic_at (l : ℕ) [NeZero l] (f : ZMod d → ℂ) (x : ZMod d) :
    periodic l f (stretchIndex l x) = f x := by
  rw [periodic,stretchIndex_val,ite_eq_left (dvd_mul_right l x.val),
    Nat.mul_div_cancel_left _ (NeZero.pos l),ZMod.natCast_zmod_val]

theorem periodic_support {f : ZMod d → ℂ} {z : ZMod (l*d)} (h : periodic l f z ≠ 0) :
    z ∈ univ.image (stretchIndex l (d := d)) := by
  have hd : l ∣ z.val := by by_contra ht;exact h (ite_eq_right ht)
  have he : z.val/l < d := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le l)
    rw [Nat.mul_div_cancel' hd]
    exact z.val_lt
  exact mem_image.mpr ⟨((z.val/l:ℕ):ZMod d),mem_univ _,by
    rw [stretchIndex,ZMod.val_cast_of_lt he,Nat.mul_div_cancel' hd,ZMod.natCast_zmod_val]⟩

theorem stretch_wave (ξ : ZMod (l*d)) (x : ZMod d) :
    wave ξ (stretchIndex l x) = wave (ξ.val:ZMod d) x := by
  have hh : stretchIndex l x = frequency (dvd_mul_left d l) x := by
    rw [frequency,show l*d/d = l by rw [Nat.mul_comm l,Nat.mul_div_cancel_left _ (NeZero.pos d)],mul_comm x.val]
    rfl
  rw [hh,wave_comm ξ,wave_comm (ξ.val:ZMod d)]
  have he := wave_frac (frequency (dvd_mul_left d l) x) (ξ.val:ℤ)
  simpa only [Int.cast_natCast,frequency_frac,ZMod.natCast_zmod_val] using
    he.trans (by rw [frequency_frac,← wave_frac] :
      additive (((ξ.val:ℤ):ℝ)*frac (frequency (dvd_mul_left d l) x)) =
        wave x ((ξ.val:ℤ):ZMod d))

theorem periodic_ft (l : ℕ) [NeZero l] (f : ZMod d → ℂ) (ξ : ZMod (l*d)) :
    ft (periodic l f) ξ = ft f (ξ.val:ZMod d) / l := by
  have hl := NeZero.pos l
  have hd := NeZero.pos d
  let v (z : ZMod (l*d)) := periodic l f z * star (wave ξ z)
  have he : ∑ z, v z = ∑ x : ZMod d, f x * star (wave (ξ.val:ZMod d) x) := by
    rw [← sum_subset (subset_univ (univ.image (stretchIndex l (d := d))))
      (f := v) (fun z _ hz => ?_),sum_image (stretchIndex_inj l d).injOn]
    · exact sum_congr rfl fun x _ => by simp only [v,periodic_at,stretch_wave]
    unfold v
    rw [not_ne_iff.mp (mt periodic_support hz),zero_mul]
  rw [ft,ft,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,ZMod.card,ZMod.card]
  change (∑ z, v z) / _ = _
  rw [he,Nat.cast_mul]
  ring

theorem periodic_bound {f : ZMod d → ℂ} (l : ℕ) [NeZero l]
    (he : ∀ ν, ‖ft f ν‖ ≤ 1 / √(d:ℝ)) (ξ : ZMod (l*d)) :
    ‖ft (periodic l f) ξ‖ ≤ √(d:ℝ) / ((l*d:ℕ):ℝ) := by
  have hl := NeZero.pos l
  have hd := NeZero.pos d
  have hd' : 0 < (d:ℝ) := by positivity
  rw [periodic_ft,norm_div,Complex.norm_natCast,Nat.cast_mul]
  refine (div_le_div_of_nonneg_right (he _) (Nat.cast_nonneg _)).trans_eq ?_
  have := Real.sqrt_pos.mpr hd'
  field_simp
  nlinarith [Real.sq_sqrt hd'.le]

end Peaks

end
end
end Complements
