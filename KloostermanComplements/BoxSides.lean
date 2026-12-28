module

public import KloostermanComplements.BoxBrun

/-! # The sides of a product box and the singleton convention -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

/-- A nonempty subinterval of a dyad, or the singleton used for a missing factor. -/
structure Side where
  scale : ℝ
  lo : ℕ
  hi : ℕ

def pad : Side := ⟨1,0,1⟩
def Side.set (P : Side) := Ioc P.lo P.hi

variable {P T Z : Side}

structure Side.Live (P : Side) (x : ℝ) : Prop where
  sift : bpZ x ≤ P.scale
  dyad : ⌊P.scale⌋₊ ≤ P.lo
  upper : P.hi ≤ ⌊2 * P.scale⌋₊

structure Side.Valid (P : Side) (x : ℝ) : Prop where
  one : 1 ≤ P.scale
  length : P.lo < P.hi
  shape : P = pad ∨ P.Live x

lemma pad_valid (x : ℝ) : pad.Valid x := ⟨le_rfl, Nat.zero_lt_one, .inl rfl⟩

@[simp] lemma pad_set : pad.set = {1} := by
  ext i
  simp only [Side.set,pad,mem_Ioc,mem_singleton]
  omega

lemma Side.Valid.pos (hp : P.Valid x) : 0 < P.scale := zero_lt_one.trans_le hp.one

lemma Side.Valid.last (hp : P.Valid x) : P.hi ∈ P.set := mem_Ioc.mpr ⟨hp.length,le_rfl⟩

lemma Side.Valid.hi_pos (hp : P.Valid x) : 1 ≤ P.hi :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hp.length)

lemma Side.Live.low (hl : P.Live x) (hi : i ∈ P.set) : P.scale < (i : ℝ) :=
  Nat.floor_lt' (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1 : 0 < i)) |>.mp
    (hl.dyad.trans_lt (mem_Ioc.mp hi).1)

lemma Side.Valid.mem (hp : P.Valid x) (hi : i ∈ P.set) :
    P.scale ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2 * P.scale := by
  rcases hp.shape with rfl | hl
  · rw [pad_set,mem_singleton] at hi
    subst i
    norm_num [pad]
  refine ⟨(hl.low hi).le,?_⟩
  have := hp.pos
  exact le_trans (Nat.cast_le.mpr ((mem_Ioc.mp hi).2.trans hl.upper)) (Nat.floor_le (by positivity))

/-- The box lies wholly between the two product endpoints. -/
structure Box (x : ℝ) (P T Z : Side) : Prop where
  left : P.Valid x
  mid : T.Valid x
  right : Z.Valid x
  inside : ∀ i ∈ P.set, ∀ j ∈ T.set, ∀ k ∈ Z.set,
    x < ((i*j*k : ℕ) : ℝ) ∧ ((i*j*k : ℕ) : ℝ) ≤ 2 * x

lemma Box.rotate (hb : Box x P T Z) : Box x T Z P := by
  refine ⟨hb.mid,hb.right,hb.left,fun j hj k hk i hi => ?_⟩
  rw [mul_comm _ i,← mul_assoc]
  exact hb.inside i hi j hj k hk

lemma Box.swap (hb : Box x P T Z) : Box x P Z T := by
  refine ⟨hb.left,hb.right,hb.mid,fun i hi k hk j hj => ?_⟩
  rw [mul_right_comm]
  exact hb.inside i hi j hj k hk

lemma Box.upper (hb : Box x P T Z) :
    ((P.hi * T.hi * Z.hi : ℕ) : ℝ) ≤ 2 * x :=
  (hb.inside _ hb.left.last _ hb.mid.last _ hb.right.last).2

lemma Box.range (hb : Box x P T Z) :
    x / 8 ≤ P.scale * T.scale * Z.scale ∧ P.scale * T.scale * Z.scale ≤ 2*x := by
  have ha := hb.left.mem hb.left.last
  have ht := hb.mid.mem hb.mid.last
  have hz := hb.right.mem hb.right.last
  have hp := hb.left.pos
  have ht' := hb.mid.pos
  have hz' := hb.right.pos
  obtain ⟨hl,hu⟩ := hb.inside _ hb.left.last _ hb.mid.last _ hb.right.last
  push_cast at hl hu
  constructor
  · have hh : x < 2 * P.scale * (2 * T.scale) * (2 * Z.scale) := by
      exact hl.trans_le (by gcongr <;> first | exact ha.2 | exact ht.2 | exact hz.2)
    linarith only [hh]
  · refine le_trans ?_ hu
    gcongr <;> first | exact ha.1 | exact ht.1 | exact hz.1

lemma Box.single (hb : Box x P pad pad) :
    ⌊x / 2⌋₊ ≤ P.lo + 1 ∧ P.hi ≤ ⌊2*x⌋₊ := by
  have h1 : 1 ∈ pad.set := by simp
  have hl := (hb.inside _ (mem_Ioc.mpr ⟨Nat.lt_succ_self _,hb.left.length⟩) 1 h1 1 h1).1
  have hu := hb.upper
  simp only [pad,mul_one] at hl hu
  refine ⟨?_,Nat.le_floor hu⟩
  refine Nat.le_of_lt (Nat.floor_lt' (Nat.succ_ne_zero _) |>.mpr ?_)
  linarith only [hl,Nat.cast_nonneg (α := ℝ) (P.lo+1)]

end
end Complements.RoughBox
