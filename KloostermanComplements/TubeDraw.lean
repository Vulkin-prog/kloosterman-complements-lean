module

public import KloostermanComplements.TubeSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting nonzero rows in the two-step box -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}

abbrev Twice (h T : ℕ) := (Fin T × Fin T) × (Fin T × Fin T) × ZMod h

def labels (d : Twice h T) :=
  (d.1.1,d.2.1.1,height d.2.2,height (d.2.2+(gap d.1:ZMod h)),
    height (d.2.2+(gap d.2.1:ZMod h)))

omit [NeZero h] in
theorem gap_restore (ht : T ≤ h) {d e : Fin T × Fin T} (ha : d.1 = e.1)
    (he : (gap d:ZMod h) = (gap e:ZMod h)) : d = e := by
  simp only [gap,Int.cast_sub,ha,sub_left_inj] at he
  exact Prod.ext ha (index_mod_inj ht he)

theorem labels_inj (ht : T ≤ h) : Function.Injective (labels (h := h) (T := T)) := by
  intro d e hd
  simp only [labels,Prod.mk.injEq,height_inj.eq_iff] at hd
  obtain ⟨ha,hb,hc,hx,hy⟩ := hd
  rw [hc] at hx hy
  exact Prod.ext (gap_restore ht ha (add_left_cancel hx))
    (Prod.ext (gap_restore ht hb (add_left_cancel hy)) hc)

def sampleBox (V : Cylinder h p → ℂ) (θ θ' : ZMod p) (d : Twice h T) :=
  rowBox V (step (track h T θ) d.1) (step (track h T θ') d.2.1) d.2.2

theorem two_draw (T : ℕ) (θ θ' : ZMod p) (V : Cylinder h p → ℂ) :
    two (track h T θ') (track h T θ) V = 𝔼 d : Twice h T, (sampleBox V θ θ' d).re := by
  unfold two oneBox
  rw [pairs (fun d : Twice h T => (sampleBox V θ θ' d).re)]
  refine expect_congr rfl fun s _ => ?_
  rw [pairs (fun d => (sampleBox V θ θ' (s,d)).re)]
  refine expect_congr rfl fun t _ => ?_
  rw [pairs,expect_re]
  rfl

theorem live_samples (ht : T ≤ h) (hh : 4*M < h) (hm : 0 < M) (hi : s ⊆ dyad M)
    (hf : tube s f q r V) (θ θ' : ZMod p) (hr : 4*r ≤ L) :
    ((univ.filter fun d : Twice h T => sampleBox V θ θ' d ≠ 0).card:ℝ) ≤
      (T:ℝ)^2*(Rows.triples s f L).card := by
  let I : Finset (Fin T × Fin T × Trip) := univ ×ˢ univ ×ˢ Rows.triples s f L
  refine FreeNumerator.count_inj (t := I) labels ?_ (fun _ _ _ _ he => labels_inj ht he) ?_
  · intro d hd
    have hu := hf.para hi hm hh (show rowBox V (step (track h T θ) d.1)
      (step (track h T θ') d.2.1) d.2.2 ≠ 0 from (mem_filter.mp hd).2)
    rw [track_eq,track_eq] at hu
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_triples.mpr
      ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,hu.2.2.2.2.mono hr⟩⟩⟩
  simp only [I,card_product,card_univ,Fintype.card_fin,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem supported_mean {ι : Type*} [Fintype ι] {F : ι → ℂ} (hu : UnitBound F)
    (hi : ((univ.filter fun i => F i ≠ 0).card:ℝ) ≤ L) :
    (𝔼 i, (F i).re) ≤ L/Fintype.card ι := by
  rw [Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right (le_trans ?_ hi) (by positivity)
  have he := sum_filter (s := univ) (p := fun i => F i ≠ 0) (f := fun i => (F i).re)
  have hs : ∑ i, (F i).re = ∑ i ∈ univ.filter (fun i => F i ≠ 0), (F i).re := by
    rw [he]
    exact sum_congr rfl fun i _ => by by_cases h : F i = 0 <;> simp [h]
  rw [hs]
  exact (sum_le_card_nsmul _ _ _ (fun i _ =>
    (Complex.re_le_norm _).trans (hu i))).trans_eq (by simp)

theorem two_sparse [NeZero T] (ht : T ≤ h) (hh : 4*M < h) (hm : 0 < M) (hi : s ⊆ dyad M)
    (hf : tube s f q r V) (hu : UnitBound V) (θ θ' : ZMod p) (hr : 4*r ≤ L) :
    two (track h T θ') (track h T θ) V ≤ (Rows.triples s f L).card / ((T:ℝ)^2*h) := by
  rw [two_draw]
  have hv : UnitBound (sampleBox (T := T) V θ θ') :=
    fun d => mean_unit fun x => ((hu.diff _).diff _) (d.2.2,x)
  refine (supported_mean hv (live_samples ht hh hm hi hf θ θ' hr)).trans_eq ?_
  simp only [Twice,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]
  have ht' : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  have hh' : (0:ℝ) < h := by exact_mod_cast NeZero.pos h
  field_simp

end Products

end
end
end Complements
