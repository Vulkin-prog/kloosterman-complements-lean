module

public import KloostermanComplements.SlopeFiber
public import KloostermanComplements.SeparateTwice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four samples as a vertical label and an integer horizontal displacement -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Plane
variable {K : Type*} [AddCommGroup K] {T R : ℕ} {i j k : Fin R}

def index (i : Fin T) : ℤ := (i.val:ℤ) + 1

theorem index_inj : Function.Injective (index (T := T)) := by
  intro i j hh
  exact Fin.ext (Int.ofNat_inj.mp (add_right_cancel hh))

theorem index_mem (i : Fin T) : 1 ≤ (index i:ℝ) ∧ (index i:ℝ) ≤ T := by
  unfold index
  push_cast
  constructor
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · exact_mod_cast i.isLt

theorem index_pos (i : Fin T) : 0 < (index i:ℝ) :=
  zero_lt_one.trans_le (index_mem i).1

theorem index_abs (i : Fin T) : |(index i:ℝ)| ≤ T := by
  rw [abs_of_pos (index_pos i)]
  exact (index_mem i).2

theorem index_diff (i j : Fin T) : |(index i:ℝ)-index j| ≤ T := by
  rw [abs_le]
  constructor <;> linarith [(index_mem i).1,(index_mem i).2,(index_mem j).1,(index_mem j).2]

theorem index_delta (i j : Fin T) : |((index i-index j:ℤ):ℝ)| ≤ T := by
  rw [Int.cast_sub]
  exact index_diff i j

def direction (i j k : Fin R) : Point := (index i-index k,index j-index k)

theorem direction_inj (k : Fin R) :
    Function.Injective (fun u : Fin R × Fin R => direction u.1 u.2 k) := by
  intro a b he
  exact Prod.ext (index_inj (sub_left_inj.mp (Prod.mk.inj he).1))
    (index_inj (sub_left_inj.mp (Prod.mk.inj he).2))

theorem direction_zero : direction i j k = 0 ↔ (i,j) = (k,k) := by
  have he : direction k k k = 0 := by simp [direction]
  exact ⟨fun h => direction_inj k (h.trans he.symm),fun h => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact he⟩

theorem direction_le (i j k : Fin R) : size (direction i j k) ≤ R :=
  max_le (index_delta _ _) (index_delta _ _)

abbrev Draw (T : ℕ) := (Fin T × Fin T) × Fin T × Fin T

def label (d : Draw T) := index d.1.1 - index d.1.2 - (index d.2.1 - index d.2.2)

def coord (d : Draw T) : Point := (index d.1.1,index d.2.1)

theorem label_le (d : Draw T) : |(label d:ℝ)| ≤ 2*T := by
  unfold label
  rw [Int.cast_sub]
  exact ((abs_sub ..).trans (add_le_add (index_delta _ _) (index_delta _ _))).trans_eq (by ring)

theorem coord_le (d : Draw T) : size (coord d) ≤ T :=
  max_le (index_abs _) (index_abs _)

theorem draw_inj {d e : Draw T} (hc : coord d = coord e) (hl : label d = label e)
    (ht : d.1.2 = e.1.2) : d = e := by
  have hx : index d.1.1 = index e.1.1 := (Prod.mk.inj hc).1
  have hy : index d.2.1 = index e.2.1 := (Prod.mk.inj hc).2
  unfold label at hl
  rw [hx,hy,ht] at hl
  exact Prod.ext (Prod.ext (index_inj hx) ht)
    (Prod.ext (index_inj hy) (index_inj (sub_right_inj.mp (sub_right_inj.mp hl))))

def shear (T : ℕ) (B L : ℤ →+ K) (i : Fin R) (t : Fin T) :=
  B (index t) - L (index i*index t)

def packet (B L : ℤ →+ K) (i j k : Fin R) (d : Draw T) :=
  fourthEntry (shear T B L) i j k d

theorem packet_eq (B L : ℤ →+ K) (i j k : Fin R) (d : Draw T) :
    packet B L i j k d = B (label d) +
      L (ordinate (direction i j k) (coord d) - index k*label d) := by
  simp only [packet,fourthEntry,minus,shear,label,ordinate,direction,coord,sub_mul,mul_sub,map_sub]
  abel

def horizontal (a : Point) (d e : Draw T) := ordinate a (coord e) - ordinate a (coord d)

theorem packet_sub (B L : ℤ →+ K) (i j k : Fin R) {d e : Draw T}
    (hl : label e = label d) :
    packet B L i j k e - packet B L i j k d = L (horizontal (direction i j k) d e) := by
  rw [packet_eq,packet_eq,hl,add_sub_add_left_eq_sub,← map_sub,sub_sub_sub_cancel_right]
  rfl

theorem horizontal_le {a : Point} (ha : size a ≤ R) (d e : Draw T) :
    |(horizontal a d e:ℝ)| ≤ 2*R*T := by
  have he : horizontal a d e = a.2*(index e.2.1-index d.2.1)-a.1*(index e.1.1-index d.1.1) :=
    by unfold horizontal ordinate coord;ring
  rw [he,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ((size_snd a).trans ha) (index_delta _ _)
    (abs_nonneg _) (by positivity)) (mul_le_mul ((size_fst a).trans ha)
      (index_delta _ _) (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Shifts

end
end
end Complements
