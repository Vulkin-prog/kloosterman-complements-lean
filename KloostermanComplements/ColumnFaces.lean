module

public import KloostermanComplements.NonzeroMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer half-spaces for two columns and for the sampled first column -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Grid

structure Face where
  a : Point
  b : Point
  k : ℤ

variable {S H K : ℝ} {M n d h T : ℕ} {s : Finset Point} {v w : Point} {c : Cell T}

namespace Face

def contains (f : Face) (v w : Point) := dot f.a v + dot f.b w < f.k

def low (H : ℝ) (f : Face) := size f.a ≤ H ∧ size f.b ≤ H

theorem open_face (a b : Point) (k : ℝ) (v w : Point) :
    (Face.mk a b ⌈k⌉).contains v w ↔ ((dot a v:ℤ):ℝ) + ((dot b w:ℤ):ℝ) < k := by
  simp only [contains,Int.lt_ceil,Int.cast_add]

theorem closed_face (a b : Point) (k : ℝ) (v w : Point) :
    (Face.mk a b (⌊k⌋+1)).contains v w ↔ ((dot a v:ℤ):ℝ) + ((dot b w:ℤ):ℝ) ≤ k := by
  simp only [contains,Int.lt_add_one_iff,Int.le_floor,Int.cast_add]

def row (h d : ℕ) (c : Cell T) (f : Face) : Point :=
  ((T:ℤ)*h) • f.a + ((d:ℤ)*label c) • f.b

def passes (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :=
  dot (f.row h d c) v < (T:ℤ)*f.k

def predicted (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :=
  (h:ℝ) * ((dot f.a v:ℤ):ℝ) + d*center c * ((dot f.b v:ℤ):ℝ)

theorem row_eval (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :
    dot (f.row h d c) v =
    ((T:ℤ)*h) * dot f.a v + d*label c * dot f.b v := by
  unfold row
  have he (u q : Point) : dot (u+q) v = dot u v + dot q v := by simp [dot];ring
  rw [he,dot_scale_row,dot_scale_row]

theorem test_real (h : ℕ) (f : Face) (v w : Point) :
    f.contains ((h:ℤ) • v) w ↔
      (h:ℝ)*((dot f.a v:ℤ):ℝ) + ((dot f.b w:ℤ):ℝ) < f.k := by
  rw [contains,dot_zsmul,← Int.cast_lt (R := ℝ)]
  push_cast
  rfl

variable [NeZero T]

theorem row_real (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :
    ((dot (f.row h d c) v:ℤ):ℝ) = T * f.predicted h d c v := by
  rw [row_eval,predicted]
  push_cast
  rw [label_real]
  ring

theorem passes_real (h d : ℕ) (c : Cell T) (f : Face) (v : Point) :
    f.passes h d c v ↔ f.predicted h d c v < f.k := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  rw [passes,← Int.cast_lt (R := ℝ),row_real,Int.cast_mul,Int.cast_natCast,
    mul_lt_mul_iff_right₀ ht]

def height (S H K : ℝ) (h d T : ℕ) := (T:ℝ)*(h+d*(K+1))*(2*H*S)

theorem row_bound {f : Face} (hf : low H f) (hc : c ∈ cells T K) (hv : size v ≤ S) :
    |((dot (f.row h d c) v:ℤ):ℝ)| ≤ height S H K h d T := by
  have hs := (size_nonneg _).trans hv
  have hh := (size_nonneg _).trans hf.1
  have hp := (abs_nonneg _).trans (center_bound hc)
  rw [row_real,abs_mul,Nat.abs_cast,height,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [predicted,add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact add_le_add (mul_le_mul_of_nonneg_left (dot_bound hf.1 hv) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (center_bound hc) (by positivity))
      (dot_bound hf.2 hv) (abs_nonneg _) (by positivity))

end Face

def inside (F : Finset Face) (v w : Point) := ∀ f ∈ F, f.contains v w
def test (F : Finset Face) (h d : ℕ) (c : Cell T) (v : Point) := ∀ f ∈ F, f.passes h d c v

def slice (s : Finset Point) (F : Finset Face) (h d : ℕ) (c : Cell T) :=
  s.filter (test F h d c)

theorem slice_subset (F : Finset Face) (h d : ℕ) (c : Cell T) :
    slice s F h d c ⊆ s := filter_subset _ _

theorem Region.slice_region [NeZero T] (hr : Region S M n s) {F : Finset Face}
    (hf : ∀ f ∈ F, Face.low H f) (hc : c ∈ cells T K)
    (hm : Face.height S H K h d T ≤ M) :
    Region S M (n+F.card) (slice s F h d c) := by
  induction F using Finset.induction_on with
  | empty =>
    have he : slice s ∅ h d c = s := by ext v; simp [slice,test]
    simpa [he] using hr
  | @insert f F hi ih =>
    have he : slice s (insert f F) h d c =
        below (slice s F h d c) (f.row h d c) ((T:ℤ)*f.k) := by
      ext v
      simp [below,slice,test,Face.passes,and_comm,and_left_comm]
    rw [he,card_insert_of_notMem hi,← add_assoc]
    apply (ih (fun g hg => hf _ (mem_insert_of_mem hg))).cut
    intro x hx
    have Hx := size_le.mpr (hr.inside (slice_subset F h d c hx))
    exact_mod_cast (Face.row_bound (h := h) (d := d) (hf f (mem_insert_self _ _)) hc Hx).trans hm

end Columns

end Plane

end
end
end Complements
