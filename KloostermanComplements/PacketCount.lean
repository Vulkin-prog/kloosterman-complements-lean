module

public import KloostermanComplements.Packets
public import KloostermanComplements.RowBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the fifteen short integer parameters -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {s : Finset Packet}

def RowTag.code (u : RowTag) := (u.p,u.r,u.k)
def Tag.code (v : Tag) := (v.ell,v.one.code,v.two.code)
theorem code_inj : Function.Injective Tag.code := by
  intro i j h
  simp only [Tag.code,RowTag.code,Prod.mk.injEq] at h
  rcases h with ⟨hl,⟨a,b,c⟩,d,e,f⟩
  exact Tag.ext hl (RowTag.ext a b c) (RowTag.ext d e f)

theorem ways_cap (w : Setting) (f : Packet → ℤ) {n : ℕ}
    (h : ∀ i ∈ s, Cap w.K n (f i)) : Ways s f (3*w.K^n) :=
  ways f (axis_size (one_le_pow₀ w.Kone)) fun i hi => mem_axis.mpr (h i hi).top

theorem ways_row (f : Packet → RowTag)
    (h : ∀ i ∈ s, Cap w.K 1 (f i).p ∧ Cap w.K 1 (f i).r ∧ Cap w.K 2 (f i).k) :
    Ways s (fun i => (f i).code) (27*w.K^4) := by
  have hp := ways_cap w (fun i => (f i).p) (s := s) (n := 1) fun i hi => (h i hi).1
  have hr := ways_cap w (fun i => (f i).r) (s := s) (n := 1) fun i hi => (h i hi).2.1
  have hk := ways_cap w (fun i => (f i).k) (s := s) (n := 2) fun i hi => (h i hi).2.2
  exact (hp.pair (hr.pair hk)).mono (by exact le_of_eq (by ring))

theorem ways_tag (f : Packet → Tag) (h : ∀ i ∈ s, Valid w i.D (f i)) :
    Ways s f (2187*w.K^9) := by
  rw [Ways,← card_image_of_injective _ code_inj,image_image]
  have hl := ways_cap w (fun i => (f i).ell) (s := s) (n := 1) fun i hi => (h i hi).ell
  have hr := ways_row (fun i => (f i).one) (w := w) (s := s) fun i hi =>
    ⟨(h i hi).prime,(h i hi).ratio,(h i hi).k⟩
  have ht := ways_row (fun i => (f i).two) (w := w) (s := s) fun i hi =>
    ⟨(h i hi).prime',(h i hi).ratio',(h i hi).k'⟩
  exact (hl.pair (hr.pair ht)).mono (le_of_eq (by ring))

theorem packet_count (w : Setting) : ((packets w).card:ℝ) ≤ w.K^20 := by
  have h (i : Packet) (hi : i ∈ packets w) : Valid w i.D i.one ∧ Valid w i.D i.two := by
    obtain ⟨e,he⟩ := mem_packets.mp hi
    exact ⟨he.first,he.last⟩
  have hd := ways_cap w Packet.D (s := packets w) (n := 1) fun i hi => (h i hi).1.minor
  have h1 := ways_tag Packet.one (w := w) (s := packets w) fun i hi => (h i hi).1
  have h2 := ways_tag Packet.two (w := w) (s := packets w) fun i hi => (h i hi).2
  have hh := hd.pair (h1.pair h2)
  have hk := w.Kpos
  have ht := hh.finish fun i _ j _ he =>
    Packet.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).1
      (Prod.mk.inj (Prod.mk.inj he).2).2
  refine ht.trans ?_
  calc
    _ = 14348907*w.K^19 := by ring
    _ ≤ w.K*w.K^19 := mul_le_mul_of_nonneg_right
      ((le_trans (by norm_num : (14348907:ℝ) ≤ 2^30) w.base).trans (w.xpow (by decide)))
        (by positivity)
    _ = _ := by ring

end Amplification

end
end
end Complements
