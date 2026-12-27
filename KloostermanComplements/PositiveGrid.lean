module

public import KloostermanComplements.FilterCost
public import FreeNumerator.Circular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A positive discrete partition of unity at all translations -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Grid

variable {T : ℕ} [NeZero T]

def index (i j : ZMod T) : ℤ := (i.val:ℤ)-j.val
def node (j : ZMod T) := (j.val:ℝ) / T
def gap (j : ZMod T) (x : ℝ) := x - node j
def packet (j : ZMod T) (x : ℝ) := ∑ i : ZMod T, additive (i.val * gap j x)
def kernel (j : ZMod T) (x : ℝ) := (‖packet j x‖ / (T:ℝ))^2

theorem node_bounds (j : ZMod T) : 0 ≤ node j ∧ node j < 1 := by
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  exact ⟨by unfold node;positivity,div_lt_one hp |>.mpr (by exact_mod_cast j.val_lt)⟩

theorem index_ne {i j : ZMod T} (h : i ≠ j) : index i j ≠ 0 :=
  sub_ne_zero.mpr fun he => h (ZMod.val_injective _ (by exact_mod_cast he))

theorem index_bound (i j : ZMod T) : |((index i j:ℤ):ℝ)| < T := by
  have h : |index i j| < (T:ℤ) := by
    have := i.val_lt
    have := j.val_lt
    rw [abs_lt,index]
    omega
  exact_mod_cast h

theorem nonneg (j : ZMod T) (x : ℝ) : 0 ≤ kernel j x := sq_nonneg _

theorem packet_sq (t : ZMod T) (x : ℝ) :
    (T:ℂ)^2 * (kernel t x:ℂ) =
    ∑ i : ZMod T, ∑ j : ZMod T, additive ((index i j:ℝ) * gap t x) := by
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have hh : (T:ℝ)^2*kernel t x = ‖packet t x‖^2 := by
    rw [kernel,div_pow];field_simp
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,hh,
    Complex.sq_norm,← Complex.mul_conj,packet,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [index,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul]
  exact (FreeNumerator.phase_sub _ _).symm

theorem translate (k : ℤ) (x : ℝ) (t : ZMod T) :
    additive ((k:ℝ)*gap t x) =
      additive ((k:ℝ)*x) * ZMod.stdAddChar (t*(-(k:ZMod T))) := by
  have he : t*(-(k:ZMod T)) = ((-(t.val:ℤ)*k:ℤ):ZMod T) := by simp
  rw [he,additive_iff_char,← additive_add,gap,node]
  push_cast
  congr 1
  ring

theorem orthogonal (i j : ZMod T) (x : ℝ) :
    ∑ t : ZMod T, additive ((index i j:ℝ)*gap t x) = if i = j then (T:ℂ) else 0 := by
  simp_rw [translate,← mul_sum,FreeNumerator.char_orthogonal]
  by_cases h : i = j
  · simp [h,index,additive_zero]
  · simp [index,sub_eq_zero,h,Ne.symm h]

theorem mass (T : ℕ) [NeZero T] (x : ℝ) :
    ∑ t : ZMod T, kernel t x = 1 := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (T:ℂ) ≠ 0 by exact_mod_cast NeZero.ne T))
  rw [Complex.ofReal_one,Complex.ofReal_sum,mul_sum]
  simp_rw [packet_sq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod T))) (t := (univ : Finset (ZMod T))) (f :=
    fun t j => additive ((index _ j:ℝ) * gap t x))]
  simp [orthogonal,ZMod.card,sq]

theorem val_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i : ZMod T, f i.val = ∑ n ∈ range T, f n :=
  sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective T h)
    (fun n hn => ⟨n,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hn)⟩) (fun _ _ => rfl)

theorem distant (t : ZMod T) (x : ℝ) {δ : ℝ} (hd : 0 < δ)
    (h : δ ≤ |gap t x - (round (gap t x):ℝ)|) :
    kernel t x ≤ 1 / ((T:ℝ)^2*δ^2) := by
  let z := gap t x
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have he : packet t x = ∑ i ∈ range T, FreeNumerator.phase z ^ i := by
    rw [← val_sum]
    exact sum_congr rfl fun i _ => FreeNumerator.phase_nat_mul _ _
  have hg : ‖packet t x‖ * ‖FreeNumerator.phase z - 1‖ ≤ 2 := by
    rw [← norm_mul,he,geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow,FreeNumerator.phase_norm,one_pow,norm_one];norm_num)
  have hc : 4*δ ≤ ‖FreeNumerator.phase z - 1‖ :=
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans (FreeNumerator.chord z)
  have hm : ‖packet t x‖ * δ ≤ 1 := by
    linarith [(mul_le_mul_of_nonneg_left hc (norm_nonneg (packet t x))).trans hg]
  rw [kernel,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_one₀ (mul_nonneg (norm_nonneg _) hd.le) hm (n := 2)
  rw [mul_pow] at hh
  calc
    _ = ‖packet t x‖ ^ 2 * δ^2 * (T:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end Grid

end Columns

end Plane

end
end
end Complements
