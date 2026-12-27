module

public import KloostermanComplements.FrameMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mass of four adjacent rows and the exact fourth-row relation -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h R T : ℕ} [NeZero h]

def rest (e : Sample R T) := (e.1,e.2.1)

omit [NeZero h] in
theorem index_mod_inj (ht : T ≤ h) {i j : Fin T}
    (he : (index i:ZMod h) = (index j:ZMod h)) : i = j := by
  simp only [index,Int.cast_add,Int.cast_one,Int.cast_natCast] at he
  have he := add_right_cancel he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le ht),ZMod.val_natCast_of_lt
    (j.isLt.trans_le ht)] at hh
  exact Fin.ext hh

omit [NeZero h] in
theorem restore (ht : T ≤ h) {d e : Sample R T} (hr : rest d = rest e)
    (hg : (gap d.2:ZMod h) = (gap e.2:ZMod h)) : d = e := by
  obtain ⟨hi,hj⟩ := Prod.mk.inj hr
  simp only [gap,Int.cast_sub,hj,sub_left_inj] at hg
  exact Prod.ext hi (Prod.ext hj (index_mod_inj ht hg))

def remaining {h R T : ℕ} (d : FourDraw h R T) :=
  (rest d.1,rest d.2.1,rest d.2.2.1)

omit [NeZero h] in
theorem vertex_inj (ht : T ≤ h) {d e : FourDraw h R T}
    (hv : vertices d = vertices e) (hr : remaining d = remaining e) : d = e := by
  obtain ⟨ha,hbc⟩ := Prod.mk.inj hr
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  simp only [vertices,front,tet,Prod.mk.injEq] at hv
  obtain ⟨⟨he,h₁⟩,h₂,h₃⟩ := hv
  rw [he] at h₁ h₂ h₃
  exact Prod.ext (restore ht ha (add_left_cancel h₃))
    (Prod.ext (restore ht hb (add_left_cancel h₂)) (Prod.ext (restore ht hc (add_left_cancel h₁)) he))

theorem vertices_count (ht : T ≤ h) (m : Tet (ZMod h)) :
    ((univ.filter fun d : FourDraw h R T => vertices d = m).card:ℝ) ≤
      ((R:ℝ)*T)^3 := by
  refine FreeNumerator.count_inj remaining (fun _ _ => mem_univ _)
    (fun _ hi _ hj => vertex_inj ht ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)) ?_
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem frame_count [NeZero R] [NeZero T] (ht : T ≤ h)
    {G : Tet (ZMod h) → ℝ} (hg : ∀ m, 0 ≤ G m) :
    frameMean R T G ≤ (∑ m, G m)/(h*(T:ℝ)^3) := by
  have hi := weighted_fiber (s := univ) (f := vertices (h := h) (R := R) (T := T))
    (fun _ _ => mem_univ _) G hg (fun m _ => vertices_count ht m)
  have hc : (Fintype.card (FourDraw h R T):ℝ) = ((R:ℝ)*T)^3*(h*(T:ℝ)^3) := by
    simp only [FourDraw,Sample,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]
    ring
  have hp : (0:ℝ) < R := by exact_mod_cast NeZero.pos R
  have tp : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  have qp : (0:ℝ) < h := by exact_mod_cast NeZero.pos h
  rw [frameMean,Fintype.expect_eq_sum_div_card,hc]
  exact (div_le_div_of_nonneg_right hi (by positivity)).trans_eq (by field_simp)

variable {M : ℝ} {a x y d : ZMod h}

theorem height_cast (m : ZMod h) : (height m:ZMod h) = m := by simp [height]

theorem height_inj : Function.Injective (height (h := h)) := fun i j he =>
  (height_cast i).symm.trans (by rw [he,height_cast])

omit [NeZero h] in
theorem height_eq {m : ℤ} (hm : m ∈ dyad M) (hp : 0 < M) (hh : 4*M < h) :
    height (m:ZMod h) = m := by
  obtain ⟨hl,hu⟩ := mem_dyad.mp hm
  have hn : (0:ℤ) ≤ m := by exact_mod_cast (hp.trans hl).le
  have hc : m < (h:ℤ) := by exact_mod_cast (show (m:ℝ) < h by linarith)
  lift m to ℕ using hn
  rw [height,Int.cast_natCast,ZMod.val_natCast_of_lt (by exact_mod_cast hc)]

theorem unwrap (hp : 0 < M) (hh : 4*M < h) (he : d = x+y-a)
    (ha : height a ∈ dyad M) (hx : height x ∈ dyad M) (hy : height y ∈ dyad M) :
    height d = height x + height y - height a := by
  let t := height x + height y - height a
  obtain ⟨al,au⟩ := mem_dyad.mp ha
  obtain ⟨xl,xu⟩ := mem_dyad.mp hx
  obtain ⟨yl,yu⟩ := mem_dyad.mp hy
  have hl : 0 ≤ (t:ℝ) := by unfold t;push_cast;linarith
  have hu : (t:ℝ) < h := by unfold t;push_cast;linarith
  have ht : d = (t:ZMod h) := by simp only [t,Int.cast_sub,Int.cast_add,height_cast,he]
  have hn : 0 ≤ t := by exact_mod_cast hl
  have hb : t < (h:ℤ) := by exact_mod_cast hu
  change height d = t
  rw [ht]
  clear ht
  generalize t = k at hn hb ⊢
  lift k to ℕ using hn
  rw [height,Int.cast_natCast,ZMod.val_natCast_of_lt (by exact_mod_cast hb)]

end Spectrum

end
end
end Complements
