module

public import KloostermanComplements.TetrahedronWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the number of completions in either direction -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}

structure Faces (p : ℕ) (M N S C r s t : ℝ) (q k l : ℤ) : Prop
    extends Resolution p M N S C where
  qpos : 0 < q
  kpos : 0 < k
  lpos : 0 < l
  first : 16*M*r ≤ 1
  second : 16*M*s ≤ 1
  third : 16*M*t ≤ 1

def cost (C S : ℝ) (q k l : ℤ) :=
  (144*q*C*S)*(144*k*C*S)*(144*l*C*S)

omit [NeZero p] in
theorem Faces.nn (ha : Faces p M N S C r s t q k l) : 0 ≤ cost C S q k l := by
  have := ha.qpos
  have := ha.kpos
  have := ha.lpos
  have := ha.constant
  have := ha.scale
  unfold cost
  positivity

variable {ι : Type*} {u : Finset ι}

omit [NeZero h] in
theorem completions (hd : Faces p M N S C r s t q k l) (hv : Localized M N S V)
    (f : ι → Tet (ZMod p)) (hi : ∀ i ∈ u, ∀ j ∈ u, f i = f j → i = j)
    (hf : ∀ i ∈ u, live V m (f i) ∧ compatible r s t q k l (f i) B) :
    (u.card:ℝ) ≤ cost C S q k l := by
  rcases u.eq_empty_or_nonempty with h₀|⟨a,ha⟩
  · rw [h₀,card_empty,Nat.cast_zero];exact hd.nn
  have hh := (hf a ha).1
  have hx := arc_choices hd.toResolution (hv _ _ hh.2.1).1 hd.qpos hd.first
    (c := charge B+B.1.2) (fun i => (f i).1.2) (s := u)
    fun i h => ⟨(hv _ _ (hf i h).1.2.1).2,(hf i h).2.2.1⟩
  have hy := arc_choices hd.toResolution (hv _ _ hh.2.2.1).1 hd.kpos hd.second
    (c := charge B+B.2.1) (fun i => (f i).2.1) (s := u)
    fun i h => ⟨(hv _ _ (hf i h).1.2.2.1).2,(hf i h).2.2.2.1⟩
  have hz := arc_choices hd.toResolution (hv _ _ hh.2.2.2).1 hd.lpos hd.third
    (c := charge B+B.2.2) (fun i => (f i).2.2) (s := u)
    fun i h => ⟨(hv _ _ (hf i h).1.2.2.2).2,(hf i h).2.2.2.2⟩
  refine ((hx.pair hy).pair hz).finish ?_
  intro i h j k he
  obtain ⟨hxy,hz'⟩ := Prod.mk.inj he
  obtain ⟨hx',hy'⟩ := Prod.mk.inj hxy
  exact hi i h j k (reconstruct ((hf i h).2.1.trans (hf j k).2.1.symm) hx' hy' hz')

omit [NeZero h] in
theorem degree_front (hd : Faces p M N S C r s t q k l) (hv : Localized M N S V)
    (m n : Tet (ZMod h)) (A : Tet (ZMod p)) :
    (((links V m n r s t q k l).filter fun z => z.1 = A).card:ℝ) ≤ cost C S q k l := by
  refine completions hd hv (B := A) (m := n) Prod.snd ?_ ?_
  · exact fun _ hi _ hj he => Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
  · rintro ⟨a,b⟩ h
    obtain ⟨hi,he⟩ := mem_filter.mp h
    obtain ⟨_,hl,hc⟩ := mem_links.mp hi
    exact ⟨hl,he ▸ hc.flip⟩

omit [NeZero h] in
theorem degree_back (hd : Faces p M N S C r s t q k l) (hv : Localized M N S V)
    (m n : Tet (ZMod h)) (B : Tet (ZMod p)) :
    (((links V m n r s t q k l).filter fun z => z.2 = B).card:ℝ) ≤ cost C S q k l := by
  refine completions hd hv (B := B) (m := m) Prod.fst ?_ ?_
  · exact fun _ hi _ hj he => Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · rintro ⟨a,b⟩ h
    obtain ⟨hi,he⟩ := mem_filter.mp h
    obtain ⟨hl,_,hc⟩ := mem_links.mp hi
    exact ⟨hl,he ▸ hc⟩

end Spectrum

end
end
end Complements
