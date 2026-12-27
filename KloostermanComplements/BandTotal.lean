module

public import KloostermanComplements.PairedSignals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite estimate for one group, including the error of the real phase -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d r : ℕ} {S J V W L U T : ℝ} {a b : ℤ}

def radius (p : ℕ) (J S : ℝ) := 4*J*S/√p

theorem radius_eq [NeZero p] (J S : ℝ) :
    2*(2*J*√p)*S/p = radius p J S := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  unfold radius
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]
  ring

theorem radius_large [NeZero p] (hj : 1 ≤ J) (hs : (p:ℝ) ≤ S) :
    1 ≤ radius p J S := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (NeZero.one_le : 1 ≤ p)
  have he : √p ≤ (p:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  rw [radius,le_div_iff₀ (by positivity),one_mul]
  exact (he.trans hs).trans (le_mul_of_one_le_left (by linarith) (by linarith))

/-- The factor 2 U M in the displacement cancels the scale J in the radius. -/
theorem square_bound [NeZero p] (hs : 0 < S)
    (hv : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2) :
    9*(radius p J S)^2*cubeBound p r +
      24*r*(radius p J S)*p*d*(2*U*(2*J*√p)) ≤ ((radius p J S)*V)^2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  unfold radius
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  ring

def parallelTerm (p : ℕ) (W J S : ℝ) := 248832*W*J^5*S^2/√p

def nonparallelTerm (W S V : ℝ) := 432*W^2*S^2*V

theorem extract_bound [NeZero p] {x : ℝ}
    (hw : 0 ≤ W) (hj : 0 < J) (hv : 0 ≤ V)
    (hx : x^2 ≤ 9*(radius p J S)^2 * ((9*W^2*p/J^2) *
        (331776*J^8*(9*(radius p J S)^2) + (9*W^2*p/J^2)*((radius p J S)*V)^2))) :
    x ≤ parallelTerm p W J S + nonparallelTerm W S V := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have ha : 0 ≤ parallelTerm p W J S := by unfold parallelTerm; positivity
  have hb : 0 ≤ nonparallelTerm W S V := by unfold nonparallelTerm; positivity
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  refine hx.trans (le_trans (le_of_eq ?_)
    (show (parallelTerm p W J S)^2 + (nonparallelTerm W S V)^2 ≤ _ by
      rw [add_sq]; linarith [mul_nonneg ha hb]))
  unfold parallelTerm nonparallelTerm radius
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  rw [show (√(p:ℝ))^4 = (p:ℝ)^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hp.le]]
  ring

namespace Data

variable [NeZero d] [Fact p.Prime] (F : Data d r) {s : Finset Point} {t : Finset (Frame p)}

theorem completed_bound (he : a*d + b*p = (1:ℤ)) (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hS : (p:ℝ) ≤ S) (hu : ∀ i, size (F.l i) ≤ U)
    (hw : 0 ≤ W) (hj : 1 ≤ J) (hf : Frame.Band t F.l W J)
    (hv : 0 ≤ V) (hv' : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2) :
    ‖∑ x ∈ square (radius p J S), F.mask p x * ∑ B ∈ t, F.signal a b s B x‖ ≤
      parallelTerm p W J S + nonparallelTerm W S V := by
  let L := radius p J S
  have hl : 1 ≤ L := radius_large hj hS
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hj' : 0 < J := by linarith
  apply extract_bound hw hj' hv
  have H := summed_cross (M := 331776*J^8) (square L) t (F.signal a b s) (F.mask p)
    (fun _ => F.mask_bound _) (fun B C => det B.dir C.dir = 0)
    (sq_nonneg (L*V)) (show 0 ≤ 9*L^2 by positivity)
    (fun B hb => B.parallel_count hj (hf.fits B hb) hf.fits)
    (fun B _ C _ => F.crossed_trivial _ _ _ B C hl)
    (fun B hb C hc hn => (F.crossed_distinct he hr hd hk hs hl hu (hf.fits B hb)
      (hf.fits C hc) (hf.good B hb) (hf.good C hc) hn).trans
        (square_bound (hp.trans_le hS) hv'))
  refine H.trans (mul_le_mul (square_size hl) ?_ (by positivity) (by positivity))
  exact mul_le_mul hf.card (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf.card (sq_nonneg _)))
    (by positivity) (by positivity)

theorem band_bound (he : a*d + b*p = (1:ℤ)) (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hS : (p:ℝ) ≤ S) (hu : ∀ i, size (F.l i) ≤ U)
    (hw : 0 ≤ W) (hj : 1 ≤ J) (hf : Frame.Band t F.l W J)
    (hv : 0 ≤ V) (hv' : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2)
    (ht : 0 < T) (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs' : s ⊆ square S) :
    ‖∑ B ∈ t, ∑ v ∈ B.points s, F.term v‖ ≤
      F.groupError W S T + (parallelTerm p W J S + nonparallelTerm W S V) := by
  have hc := F.compare_band he ht ho hs' hS (radius_eq (p := p) J S).le
    (by linarith) hf
  have hm := F.completed_bound he hr hd hk hs hS hu hw hj hf hv hv'
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hc hm)

end Data

end Plane

end
end
end Complements
