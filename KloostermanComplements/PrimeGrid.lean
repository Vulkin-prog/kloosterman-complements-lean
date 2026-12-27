module

public import KloostermanComplements.PrimeUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous endpoint bound on a finite mesh -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FixedPrime
open Filter
open scoped ArithmeticFunction BigOperators

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

/-- The extra point makes the right neighbour available even at the last endpoint. -/
def grid (D : ℝ) := Icc 1 (⌊D⌋₊+1)
def point (X D : ℝ) (i : ℕ) := min X (i * (X/D))
def charge (F : ℝ → ℕ → ℝ) (X D : ℝ) (q : ℕ) :=
  ∑ i ∈ grid D, |error F (point X D i) q|

theorem grid_card (hd : 1 ≤ D) : ((grid D).card:ℝ) ≤ 2*D := by
  have hh := Nat.floor_le (zero_le_one.trans hd)
  rw [grid,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linarith

theorem point_lower (hx : 0 ≤ X) (hd : 1 ≤ D) (hi : i ∈ grid D) :
    X/D ≤ point X D i := by
  have := zero_lt_one.trans_le hd
  exact le_min (div_le_self hx hd) (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (mem_Icc.mp hi).1))

theorem point_upper (X D : ℝ) (i : ℕ) : point X D i ≤ X := min_le_left _ _

theorem mesh_step (hx : 0 < X) (hd : 1 ≤ D) (hy : 0 ≤ y) (hu : y ≤ X) :
    ∃ i : ℕ, i ≤ ⌊D⌋₊ ∧ point X D i ≤ y ∧ y ≤ point X D (i+1) ∧
      point X D (i+1) - point X D i ≤ X/D := by
  have hp := zero_lt_one.trans_le hd
  have ht : 0 < X/D := by positivity
  let i := ⌊y/(X/D)⌋₊
  have hb : i ≤ ⌊D⌋₊ := Nat.floor_mono ((div_le_div_of_nonneg_right hu ht.le).trans_eq
    (by field_simp))
  have hl : (i:ℝ)*(X/D) ≤ y := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hhi : y ≤ (↑(i+1:ℕ):ℝ)*(X/D) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (y/(X/D)))).le
  refine ⟨i,hb,(min_le_right _ _).trans hl,le_min hu hhi,?_⟩
  rw [point,point,min_eq_right (hl.trans hu),sub_le_iff_le_add]
  exact (min_le_right _ _).trans_eq (by push_cast; ring)

theorem charge_nn (F : ℝ → ℕ → ℝ) (X D : ℝ) (q : ℕ) : 0 ≤ charge F X D q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem on_mesh (h0 : F 0 q = 0) (hx : 0 ≤ X) (hi : i ≤ ⌊D⌋₊+1) :
    |error F (point X D i) q| ≤ charge F X D q := by
  rcases Nat.eq_zero_or_pos i with h|h
  · rw [h,point,Nat.cast_zero,zero_mul,min_eq_right hx,error,h0,zero_div,sub_zero,abs_zero]
    exact charge_nn ..
  exact single_le_sum (f := fun i => |error F (point X D i) q|)
    (fun _ _ => abs_nonneg _) (show i ∈ grid D from mem_Icc.mpr ⟨h,hi⟩)

theorem between {u v : ℝ} (h : Monotone (fun y => F y q))
    (hl : u ≤ y) (hu : y ≤ v) (hw : v-u ≤ D)
    (he : |error F u q| ≤ C) (hf : |error F v q| ≤ C) :
    |error F y q| ≤ C + D*(1/(q.totient:ℝ)) := by
  have h1 : 0 ≤ 1/(q.totient:ℝ) := by positivity
  have e (w : ℝ) : error F w q = F w q - w*(1/(q.totient:ℝ)) := by
    unfold error; ring
  rw [e,abs_le] at he hf ⊢
  constructor
  · have hb := mul_le_mul_of_nonneg_right (show y-u ≤ D by linarith) h1
    have hh : F u q ≤ F y q := h hl
    linarith
  · have hb := mul_le_mul_of_nonneg_right (show v-y ≤ D by linarith) h1
    have hh : F y q ≤ F v q := h hu
    linarith

theorem mesh_error (hx : 0 < X) (hd : 1 ≤ D)
    (h : Monotone (fun y => F y q)) (h0 : F 0 q = 0) (hy : 0 ≤ y) (hu : y ≤ X) :
    |error F y q| ≤ charge F X D q + X/D*(1/(q.totient:ℝ)) := by
  obtain ⟨i,hi,hl,hr,hw⟩ := mesh_step hx hd hy hu
  exact between h hl hr hw (on_mesh h0 hx.le (Nat.le_succ_of_le hi))
    (on_mesh h0 hx.le (Nat.succ_le_succ hi))

end FixedPrime

end
end
end Complements
