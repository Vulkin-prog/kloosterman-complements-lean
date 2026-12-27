module

public import KloostermanComplements.Parallelograms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pruning all four exceptional sets and the two short gaps -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

open FreeNumerator

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}

def Good (f : ℤ → ℝ) (M Z : ℝ) (t : Trip) :=
  Simple Z (Z^47/M^2) (f t.2.2)

def Far (L : ℝ) (t : Trip) := L ≤ |(t.2.2:ℝ)-t.1|

def swapT (t : Trip) : Trip := (t.1,t.2.2,t.2.1)

def flipT (t : Trip) : Trip := (t.2.1,t.1,t.2.1+t.2.2-t.1)

variable {T : Finset Trip}

structure Sym (T : Finset Trip) (g : Trip → Trip) : Prop where
  inj : Function.Injective g
  preserves : ∀ t ∈ T, g t ∈ T

theorem swap_sym {w : ℝ} : Sym (triples s f w) swapT := by
  refine ⟨Function.LeftInverse.injective (g := swapT) (fun _ => rfl),?_⟩
  rintro ⟨a,x,y⟩ h
  exact mem_triples.mpr (mem_triples.mp h).switch

theorem flip_sym {w : ℝ} : Sym (triples s f w) flipT := by
  refine ⟨Function.LeftInverse.injective (g := flipT) ?_,?_⟩
  · rintro ⟨a,x,y⟩
    simp [flipT]
  · rintro ⟨a,x,y⟩ h
    exact mem_triples.mpr (mem_triples.mp h).flip

theorem Sym.trans {g k : Trip → Trip} (h : Sym T g) (ht : Sym T k) : Sym T (k ∘ g) :=
  ⟨ht.inj.comp h.inj,fun t he => ht.preserves _ (h.preserves t he)⟩

theorem sym_id : Sym T id := ⟨Function.injective_id,fun _ h => h⟩

theorem prune {V U : ℝ} {S : Finset Trip} {P : Trip → Prop} {g : Trip → Trip}
    (ht : Sym T g) (hb : ((T.filter fun t => ¬ P t).card:ℝ) ≤ V)
    (hs : S ⊆ T) (hn : U+V < (S.card:ℝ)) :
    ∃ r : Finset Trip, r ⊆ S ∧ U < (r.card:ℝ) ∧ ∀ t ∈ r, P (g t) := by
  have he := count_inj (s := S.filter fun t => ¬ P (g t)) g
    (fun t h => mem_filter.mpr ⟨ht.preserves t (hs (mem_filter.mp h).1),(mem_filter.mp h).2⟩)
    (fun _ _ _ _ h => ht.inj h) hb
  refine ⟨_,filter_subset (fun t => P (g t)) S,?_,fun _ h => (mem_filter.mp h).2⟩
  by_contra! h
  exact (not_lt.mpr (count_or _ h he)) hn

theorem short_last {w L : ℝ} (hm : 1 ≤ M) (hs : s ⊆ dyad M) (hl : 1 ≤ L) :
    (((triples s f w).filter fun t => ¬ Far L t).card:ℝ) ≤ 12*M^2*L := by
  have ht : ((dyad M ×ˢ dyad M).card:ℝ) ≤ (2*M)*(2*M) := by
    rw [card_product,Nat.cast_mul]
    exact mul_self_le_mul_self (by positivity) (dyad_bound hm)
  refine (card_le_image_pair (fun t : Trip => (t.1,t.2.1))
    (fun t => t.2.2-t.1) ?_ ?_ ?_ ht (Plane.axis_size hl)).trans_eq (by ring)
  · rintro ⟨a,x,y⟩ h
    have hu := mem_triples.mp (mem_filter.mp h).1
    exact mem_product.mpr ⟨hs hu.1,hs hu.2.1⟩
  · rintro ⟨a,x,y⟩ h
    exact Plane.mem_axis.mpr (by rw [Int.cast_sub];exact (lt_of_not_ge (mem_filter.mp h).2).le)
  · rintro ⟨a,x,y⟩ _ ⟨a',x',y'⟩ _ he hj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact congrArg (fun z => (a,x,z)) (sub_left_inj.mp hj)

theorem select_four {V U L w : ℝ} {P : ℤ → Prop}
    (hb : (((triples s f w).filter fun t => ¬ P t.2.2).card:ℝ) ≤ V)
    (hl : (((triples s f w).filter fun t => ¬ Far L t).card:ℝ) ≤ U)
    (ht : 4*V+2*U < ((triples s f w).card:ℝ)) :
    ∃ a x y, Para s f w a x y ∧ P a ∧ P x ∧ P y ∧ P (x+y-a) ∧
      L ≤ |(x:ℝ)-a| ∧ L ≤ |(y:ℝ)-a| := by
  let T := triples s f w
  have hh : 0+U+U+V+V+V+V < (T.card:ℝ) := by change 4*V+2*U < (T.card:ℝ) at ht;linarith
  obtain ⟨r₁,h₁,u₁,p₁⟩ := prune (P := fun t => P t.2.2)
    (flip_sym.trans swap_sym) hb (Subset.refl T) hh
  obtain ⟨r₂,h₂,u₂,p₂⟩ := prune (P := fun t => P t.2.2) swap_sym hb h₁ u₁
  obtain ⟨r₃,h₃,u₃,p₃⟩ := prune (P := fun t => P t.2.2) sym_id hb (h₂.trans h₁) u₂
  obtain ⟨r₄,h₄,u₄,p₄⟩ := prune (P := fun t => P t.2.2) flip_sym hb (h₃.trans (h₂.trans h₁)) u₃
  have hs := h₄.trans (h₃.trans (h₂.trans h₁))
  obtain ⟨r₅,h₅,u₅,p₅⟩ := prune swap_sym hl hs u₄
  obtain ⟨r₆,h₆,u₆,p₆⟩ := prune sym_id hl (h₅.trans hs) u₅
  obtain ⟨⟨a,x,y⟩,hi⟩ := card_pos.mp (by exact_mod_cast u₆ : 0 < r₆.card)
  have he := h₅ (h₆ hi)
  exact ⟨a,x,y,mem_triples.mp (hs he),p₁ _ (h₂ (h₃ (h₄ he))),p₂ _ (h₃ (h₄ he)),
    p₃ _ (h₄ he),p₄ _ he,p₅ _ (h₆ hi),p₆ _ hi⟩

theorem select_simple (hz : Threshold B Z) (hb : 6 ≤ B)
    (hm : Z^49 ≤ M) (hn : M ≤ N) (hs : s ⊆ dyad M)
    (hw : ∀ i ∈ s, Near (i*f i-b) (Z/N))
    (ht : 32*M^3/(B*Z) < ((triples s f (Z/(M*N))).card:ℝ)) :
    ∃ a x y, Para s f (Z/(M*N)) a x y ∧ Simple Z (Z^47/M^2) (f a) ∧
      Simple Z (Z^47/M^2) (f x) ∧ Simple Z (Z^47/M^2) (f y) ∧
      Simple Z (Z^47/M^2) (f (x+y-a)) ∧ M/(B*Z) ≤ |(x:ℝ)-a| ∧ M/(B*Z) ≤ |(y:ℝ)-a| := by
  have hz' := zero_lt_one.trans_le hz.one
  have hb' := zero_lt_one.trans_le hz.constant
  have hu : B*Z ≤ M := by
    have hu := (hz.geometry hm)
    exact (le_self_pow₀ (le_trans (by norm_num) hu.1) (by decide : 48 ≠ 0)).trans hu.2
  have hL : 1 ≤ M/(B*Z) := (one_le_div (by positivity)).mpr hu
  refine select_four (P := fun t => Simple Z (Z^47/M^2) (f t)) (bad_last hz hb hm hn hs hw)
    (short_last (hz.marker hm) hs hL) ?_
  exact lt_of_eq_of_lt (by ring) ht

end Rows

end
end
end Complements
