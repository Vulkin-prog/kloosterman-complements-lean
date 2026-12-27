module

public import KloostermanComplements.BoundaryBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting pairs of a column and an integer grid label near a boundary -/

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

variable {S L W K P : ℝ} {d h T : ℕ} {s : Finset Point} {f : Face} {b v : Point}

def orthogonalStrip (s : Finset Point) (b : Point) (P : ℝ) :=
  s.filter fun v => |((dot b v:ℤ):ℝ)| ≤ P

theorem strip_count (hb : b ≠ 0) (hs : s ⊆ square S) (hS : 1 ≤ S) (hp : 1 ≤ P) :
    ((orthogonalStrip s b P).card:ℝ) ≤ 9*S*P := by
  let pair (v : Point) : Point := (if b.1 = 0 then v.1 else v.2, dot b v)
  have he : Function.Injective pair := by
    intro x y he
    have ha := congrArg Prod.fst he
    have hd := congrArg Prod.snd he
    by_cases h : b.1 = 0
    · have h' : b.2 ≠ 0 := fun h₂ => hb (Prod.ext h h₂)
      simp [pair,h,dot] at ha hd
      exact Prod.ext ha (hd.resolve_right h')
    simp [pair,h] at ha
    simp only [pair,dot,ha,add_left_inj] at hd
    exact Prod.ext (mul_left_cancel₀ h hd) ha
  have hc : (orthogonalStrip s b P).card ≤ (axis S ×ˢ axis P).card := by
    refine card_le_card_of_injOn pair ?_ he.injOn
    intro x hx
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_square.mp (hs hl)
    exact mem_product.mpr ⟨mem_axis.mpr (by simp only [pair];split <;> assumption),
      mem_axis.mpr hr⟩
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul (axis_size hS) (axis_size hp) (by positivity) (by linarith)).trans_eq (by ring)

variable [NeZero T]

theorem Face.label_difference {a c : Cell T}
    (ha : f.close W h d a v) (hc : f.close W h d c v) :
    |((label a-label c:ℤ):ℝ)| * d * |((dot f.b v:ℤ):ℝ)| ≤ 2*T*W := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  have he : ((label a-label c:ℤ):ℝ) * d * ((dot f.b v:ℤ):ℝ) =
      T*((f.predicted h d a v - f.k) - (f.predicted h d c v - f.k)) := by
    rw [Int.cast_sub,label_real,label_real,predicted,predicted]
    ring
  rw [← Nat.abs_cast (R := ℝ) d,← abs_mul,← abs_mul,he,abs_mul,abs_of_pos ht]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha.2 hc.2)) ht.le) ?_
  exact le_of_eq (by ring)

def meetings (K W : ℝ) (h d T : ℕ) [NeZero T] (f : Face) (v : Point) :=
  (cells T K).filter fun c => f.close W h d c v

theorem meetings_count [NeZero d] (hP : 0 < P) (hL : 1 ≤ L) (hp : P < |((dot f.b v:ℤ):ℝ)|)
    (hw : 2*T*W ≤ L*d*P) :
    ((meetings K W h d T f v).card:ℝ) ≤ 3*L := by
  by_cases hh : (meetings K W h d T f v).Nonempty
  · obtain ⟨c,hc⟩ := hh
    refine le_trans ?_ (axis_size hL)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun a => label a - label c) ?_
      (fun a _ b _ he => label_inj (sub_left_inj.mp he))
    intro a ha
    apply mem_axis.mpr
    have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos _
    apply le_of_mul_le_mul_right _ hd
    apply le_of_mul_le_mul_right _ hP
    exact (mul_le_mul_of_nonneg_left hp.le (by positivity)).trans
      ((Face.label_difference (mem_filter.mp ha).2 (mem_filter.mp hc).2).trans hw)
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  linarith

theorem incidence (s : Finset Point) (K W : ℝ) (h d : ℕ) (f : Face) :
    ∑ c ∈ cells T K, ((band s W h d c f).card:ℝ) =
    ∑ v ∈ s, ((meetings K W h d T f v).card:ℝ) := by
  simp only [band,meetings,← sum_boole]
  exact sum_comm

def bandCost (S P K L : ℝ) (T : ℕ) :=
  27*S*P*K*T + 27*S^2*L

theorem total_bands [NeZero d] (hs : s ⊆ square S) (hS : 1 ≤ S) (hp : 1 ≤ P)
    (hk : 1 ≤ K) (hL : 1 ≤ L) (hw : 2*T*W ≤ L*d*P) (f : Face) (h : ℕ) :
    ∑ c ∈ cells T K, ((band s W h d c f).card:ℝ) ≤ bandCost S P K L T := by
  have h₀ : 0 ≤ L := by linarith
  have h₁ : 0 ≤ K := by linarith
  have h₂ : 0 < P := by linarith
  have h₃ : 0 < S := by linarith
  by_cases hb : f.b = 0
  · have he (c : Cell T) : band s W h d c f = ∅ := by ext v; simp [band,Face.close,hb]
    simp only [he,card_empty,Nat.cast_zero,sum_const_zero]
    unfold bandCost;positivity
  rw [incidence]
  have hv (v : Point) (_ : v ∈ s) :
      ((meetings K W h d T f v).card:ℝ) ≤
      (if |((dot f.b v:ℤ):ℝ)| ≤ P then 3*K*T else 0) + 3*L := by
    split
    · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
        ((cells_size hk).trans (le_add_of_nonneg_right (by positivity)))
    · next ht =>
      rw [zero_add]
      exact meetings_count h₂ hL (lt_of_not_ge ht) hw
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hi := strip_count hb hs hS hp
  have hj : (s.card:ℝ) ≤ 9*S^2 := (Nat.cast_le.mpr (card_le_card hs)).trans (square_size hS)
  exact (add_le_add (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 3*K*T))
    (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*L))).trans_eq
      (by unfold bandCost;ring)

end Columns

end Plane

end
end
end Complements
