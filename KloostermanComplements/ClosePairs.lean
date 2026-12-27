module

public import KloostermanComplements.Popular
public import KloostermanComplements.KeyPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Many pairs at a controlled distance in a dense set -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {ι κ : Type*} [DecidableEq κ] {M D L : ℝ} {a b : ℤ} {s : Finset ℤ}

theorem collision_count {s : Finset ι} {t : Finset κ} (f : ι → κ) (h : ∀ i ∈ s, f i ∈ t)
    (ht : (t.card:ℝ) ≤ L) :
    (s.card:ℝ)^2 ≤ L*((matching s f).card:ℝ) := by
  simpa [doubled] using square_by f h ht (fun _ => 1) (by simp) (fun _ => 1)

def bucket (L : ℝ) (i : ℤ) := ⌊(i:ℝ)/L⌋

theorem bucket_mem (hl : 0 < L) (ha : a ∈ dyad M) :
    bucket L a ∈ Plane.axis (2*M/L) := by
  obtain ⟨hl',hu⟩ := mem_dyad.mp ha
  have hp : 0 ≤ (a:ℝ) := by linarith
  have hn := Int.floor_nonneg.mpr (div_nonneg hp hl.le)
  rw [Plane.mem_axis,bucket,abs_of_nonneg (by exact_mod_cast hn)]
  exact (Int.floor_le _).trans (div_le_div_of_nonneg_right hu hl.le)

theorem bucket_close (hl : 0 < L) (he : bucket L a = bucket L b) : |(a:ℝ)-b| ≤ L := by
  have h1 := Int.floor_le ((a:ℝ)/L)
  have h2 := Int.lt_floor_add_one ((a:ℝ)/L)
  unfold bucket at he
  rw [he] at h1 h2
  rw [← div_le_one hl,show |(a:ℝ)-b|/L = |((a:ℝ)-b)/L| by rw [abs_div,abs_of_pos hl],
    sub_div,abs_le]
  constructor <;> linarith [Int.floor_le ((b:ℝ)/L),Int.lt_floor_add_one ((b:ℝ)/L)]

theorem short_pairs (h : s ⊆ dyad M) (hl : 0 < L) (hu : L ≤ M) :
    (s.card:ℝ)^2*L ≤ 6*M*((matching s (bucket L)).card:ℝ) := by
  have ht := Plane.axis_size (show 1 ≤ 2*M/L from (one_le_div hl).mpr (by linarith))
  have he := collision_count (s := s) (bucket L) (fun _ hi => bucket_mem hl (h hi)) ht
  rw [show 3*(2*M/L) = 6*M/L by ring,div_mul_eq_mul_div,le_div_iff₀ hl] at he
  exact he

def tight (s : Finset ℤ) (L D : ℝ) :=
  (matching s (bucket L)).filter fun z => L/(100*D) ≤ |(z.1:ℝ)-z.2|

theorem count_too_close (hd : 0 < D) (hl : 100*D ≤ L) :
    (((matching s (bucket L) \ tight s L D).card):ℝ) ≤ s.card*(3*(L/(100*D))) := by
  have hh := Plane.axis_size ((one_le_div (by positivity : 0 < 100*D)).mpr hl)
  refine FreeNumerator.card_le_image_pair Prod.fst (fun z => z.1-z.2)
    (fun z hz => (mem_matching.mp (mem_sdiff.mp hz).1).1) ?_ ?_ le_rfl hh
  · intro z hz
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hz
    rw [Plane.mem_axis,Int.cast_sub]
    exact (lt_of_not_ge (fun he => hj (mem_filter.mpr ⟨hi,he⟩))).le
  · intro i _ j _ he hf
    exact Prod.ext he (by omega)

theorem tight_lower (h : s ⊆ dyad M) (hd : 0 < D) (hs : M/D ≤ s.card)
    (hl : 100*D ≤ L) (hu : L ≤ M) :
    M*L/(12*D^2) ≤ ((tight s L D).card:ℝ) := by
  have lp : 0 < L := by linarith
  have mp : 0 < M := by linarith
  have ht := count_too_close (s := s) hd hl
  have hm := short_pairs h lp hu
  have hsub : tight s L D ⊆ matching s (bucket L) := filter_subset _ _
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add] at he
  rw [← he] at hm
  have hn := (div_le_iff₀ hd).mp hs
  have hc : 6*M*(((matching s (bucket L) \ tight s L D).card):ℝ) ≤
      (s.card:ℝ)^2*L/2 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) ht
      (Nat.cast_nonneg _) (by positivity)).trans ?_
    field_simp
    nlinarith
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) lp.le
  have hj : (M/D)^2*L ≤ 12*M*((tight s L D).card:ℝ) := by linarith
  field_simp at hj ⊢
  linarith

end Rows

end
end
end Complements
