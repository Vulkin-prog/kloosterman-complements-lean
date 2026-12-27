module

public import KloostermanComplements.ParallelRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partition of primitive points by indexed projective lines -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p r : ℕ} {S : ℝ} {x : Point} {s : Finset Point}

def visible (s : Finset Point) : Finset Point := s.filter primitive

@[simp] theorem mem_visible : x ∈ visible s ↔ x ∈ s ∧ primitive x := mem_filter

theorem size_one (hx : x ≠ 0) : 1 ≤ size x := by
  by_cases h : x.1 = 0
  · have hh : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h h₂)
    exact le_trans (by exact_mod_cast Int.one_le_abs hh) (size_snd x)
  exact le_trans (by exact_mod_cast Int.one_le_abs h) (size_fst x)

namespace Frame

def distinct (t : Finset (Frame p)) : Prop := Set.InjOn (key (p := p)) (t : Set (Frame p))

theorem distinct.sub {t a : Finset (Frame p)} (ht : distinct t) (ha : a ⊆ t) :
    distinct a := fun _ hb _ hc he => ht (ha hb) (ha hc) he

theorem family [Fact p.Prime] (s : Finset Point) :
    ∃ t : Finset (Frame p), distinct t ∧ (visible s).image (line p) = t.image key := by
  let k := (visible s).image (line p)
  have ex (K : {K // K ∈ k}) : ∃ B : Frame p, B.key = K.val := by
    obtain ⟨v,hv,he⟩ := mem_image.mp K.property
    obtain ⟨B,hB⟩ := frame_exists ((mem_visible.mp hv).2.red_ne (p := p))
    exact ⟨B,hB.trans he⟩
  let F (K : {K // K ∈ k}) := (ex K).choose
  have hf (K : {K // K ∈ k}) : (F K).key = K.val := (ex K).choose_spec
  refine ⟨k.attach.image F,?_,?_⟩
  · intro B hb C hc he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact congrArg F (Subtype.ext ((hf i).symm.trans (he.trans (hf j))))
  · change k = _
    ext K
    constructor
    · intro hk
      exact mem_image.mpr ⟨F ⟨K,hk⟩,mem_image.mpr ⟨⟨K,hk⟩,mem_attach _ _,rfl⟩,hf _⟩
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [hf]
      exact i.property

def points (B : Frame p) (s : Finset Point) :=
  (visible s).filter fun v => line p v = B.key

theorem mem_points [Fact p.Prime] {B : Frame p} :
    x ∈ B.points s ↔ (x ∈ s ∧ primitive x) ∧ x ∈ B.key := by
  rw [points,mem_filter,mem_visible]
  exact and_congr_right fun h => (in_line B.prim.red_ne h.2.red_ne).symm

theorem point_count [Fact p.Prime] (B : Frame p) (hS : (p:ℝ) ≤ S) (hs : s ⊆ square S) :
    ((B.points s).card:ℝ) ≤ 36*S^2/p :=
  line_count hS B.prim.red_ne (fun _ hx => hs (mem_points.mp hx).1.1)
    fun _ hx => (mem_points.mp hx).2

theorem partition {M : Type*} [AddCommMonoid M] {t : Finset (Frame p)} (ht : distinct t)
    (hi : (visible s).image (line p) = t.image key) (g : Point → M) :
    ∑ v ∈ visible s, g v = ∑ B ∈ t, ∑ v ∈ B.points s, g v := by
  have hm : ∀ i ∈ visible s, line p i ∈ t.image key :=
    fun i hi' => hi ▸ mem_image_of_mem _ hi'
  rw [← sum_fiberwise_of_maps_to hm, sum_image (show Set.InjOn (key (p := p)) (t : Set (Frame p)) from ht)]
  rfl

variable {t : Finset (Frame p)} {l : Fin r → Point} {Z : ℝ}

theorem distinct.card (ht : distinct t) (hb : ∀ B ∈ t, size B.b ≤ S) :
    (t.card:ℝ) ≤ 9*S^2 := by
  rcases t.eq_empty_or_nonempty with h|⟨B,hB⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have hm : Set.MapsTo (b (p := p)) (t : Set (Frame p)) ↑(square S) :=
    fun C hc => size_le.mp (hb C hc)
  have hi : Set.InjOn (b (p := p)) (t : Set (Frame p)) :=
    fun _ h _ g he => ht h g (congrArg (line p) he)
  exact (Nat.cast_le.mpr (card_le_card_of_injOn _ hm hi)).trans
    (square_size ((size_one B.prim.nonzero).trans (hb B hB)))

def unblocked (B : Frame p) (l : Fin r → Point) := ∀ i, perp (l i) ∉ B.key

theorem blocked_count [Fact p.Prime] (ht : distinct t) (hl : ∀ i, red p (perp (l i)) ≠ 0) :
    (t.filter (fun B => ¬ B.unblocked l)).card ≤ r := by
  let a := t.filter (fun B => ¬ B.unblocked l)
  have hj : Set.InjOn (key (p := p)) (a : Set (Frame p)) := ht.sub (filter_subset _ _)
  have hi : a.image key ⊆ univ.image (fun i => line p (perp (l i))) := by
    intro K hk
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hk
    obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp hB).2
    exact mem_image.mpr ⟨i,mem_univ _,line_eq B.prim.red_ne (hl _) (not_not.mp hi)⟩
  exact (card_image_iff.mpr hj).symm.le.trans ((card_le_card hi).trans
    (card_image_le.trans (by simp)))

def keep (B : Frame p) (l : Fin r → Point) (Z : ℝ) :=
  B.unblocked l ∧ √p ≤ Z * size B.b

theorem discarded [Fact p.Prime] (ht : distinct t)
    (hl : ∀ i, red p (perp (l i)) ≠ 0) (hz : 0 < Z) :
    ((t.filter (fun B => ¬ B.keep l Z)).card:ℝ) ≤ r + 9*p/Z^2 := by
  let a := t.filter (fun B => ¬ B.unblocked l)
  let c := t.filter (fun B => size B.b < √p/Z)
  have hc : (c.card:ℝ) ≤ 9*p/Z^2 := by
    apply ((ht.sub (show c ⊆ t from filter_subset _ _)).card (S := √p/Z)
      fun B hB => le_of_lt (mem_filter.mp hB).2).trans_eq
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_div_assoc]
  have hi : t.filter (fun B => ¬ B.keep l Z) ⊆ a ∪ c := by
    intro B hB
    obtain ⟨hb,hk⟩ := mem_filter.mp hB
    rw [mem_union]
    by_cases h : B.unblocked l
    · have h' : Z * size B.b < √p := lt_of_not_ge fun g => hk ⟨h,g⟩
      exact Or.inr (mem_filter.mpr ⟨hb,(lt_div_iff₀ hz).mpr (by rwa [mul_comm])⟩)
    exact Or.inl (mem_filter.mpr ⟨hb,h⟩)
  refine (Nat.cast_le.mpr ((card_le_card hi).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (blocked_count ht hl)) hc

end Frame

end Plane

end
end
end Complements
