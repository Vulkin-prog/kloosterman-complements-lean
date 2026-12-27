module

public import KloostermanComplements.GroupCauchy
public import KloostermanComplements.ExtendedWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing the finite phases on the intersection of two pulled domains -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d r : ℕ}

namespace Data
variable (F : Data d r) [NeZero d] [Fact p.Prime]

def mirrored (i : Fin r) (z : ℤ) := star (F.f i z)

omit [NeZero d] in
theorem mirrored_small : small F.mirrored := by
  intro i z
  rw [mirrored,norm_star]
  exact F.hf _ _

omit [NeZero d] [Fact p.Prime] in
theorem mirrored_factor (B : Frame p) (x : Point) :
    factor (F.rows B) F.mirrored x = star (factor (F.rows B) F.f x) := by
  simp [factor,mirrored,star_prod]

def multiplier (b : ℤ) (B C : Frame p) (v : Residue d) :=
  F.periodic b B v * star (F.periodic b C v)

omit [Fact p.Prime] in
theorem multiplier_bound (b : ℤ) (B C : Frame p) (v : Residue d) :
    ‖F.multiplier b B C v‖ ≤ 1 := by
  rw [multiplier,norm_mul,norm_star]
  exact unit_mul (F.periodic_bound _ _ _) (norm_nonneg _) (F.periodic_bound _ _ _)

def coefficient (a : ℤ) (B C : Frame p) :=
  ((F.k*a:ℤ):ZMod p) * (F.D:ZMod p) * det B.dir C.dir

omit [NeZero d] in
theorem coefficient_ne {a b : ℤ} (he : a*d + b*p = (1:ℤ))
    (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0) {B C : Frame p} (hn : det B.dir C.dir ≠ 0) :
    F.coefficient a B C ≠ 0 := by
  have ha : (a:ZMod p) ≠ 0 := by
    have H := congrArg (Int.cast (R := ZMod p)) he
    intro hz
    simp [hz] at H
  rw [coefficient,Int.cast_mul,mul_right_comm (F.k:ZMod p),← Int.cast_mul]
  exact mul_ne_zero (mul_ne_zero hk ha) hn

theorem signal_pair (a b : ℤ) (s : Finset Point) (B C : Frame p) {x : Point}
    (hb : B.apply x ∈ s) (hc : C.apply x ∈ s) :
    F.signal a b s B x * star (F.signal a b s C x) =
    pairTerm B.dir C.dir (F.rows B) (F.rows C) F.f F.mirrored
      (F.multiplier b B C) ZMod.stdAddChar (F.coefficient a B C) x := by
  rw [signal,signal,ite_eq_left hb,ite_eq_left hc,main,main,pairTerm,multiplier,
    F.mirrored_factor,coefficient,← B.twist_pair F.coherent _ C]
  simp only [star_mul]
  ring

theorem paired_cross (a b : ℤ) (s : Finset Point) (B C : Frame p) (L : ℝ) :
    cross (square L) (F.signal a b s) B C =
      ∑ x ∈ B.domain L s ∩ C.domain L s,
        pairTerm B.dir C.dir (F.rows B) (F.rows C) F.f F.mirrored
          (F.multiplier b B C) ZMod.stdAddChar (F.coefficient a B C) x := by
  let t := B.domain L s ∩ C.domain L s
  trans ∑ x ∈ t, F.signal a b s B x * star (F.signal a b s C x)
  · symm
    refine sum_subset (show t ⊆ square L from fun _ h => B.domain_sub _ _ (mem_inter.mp h).1)
      fun x hx hn => ?_
    by_cases h : B.apply x ∈ s
    · have h' : C.apply x ∉ s := fun g =>
        hn (mem_inter.mpr ⟨B.mem_domain.mpr ⟨hx,h⟩,C.mem_domain.mpr ⟨hx,g⟩⟩)
      simp [signal,h']
    simp [signal,h]
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨hb,hc⟩ := mem_inter.mp hx
    exact F.signal_pair _ _ _ _ _ (B.mem_domain.mp hb).2 (C.mem_domain.mp hc).2

theorem crossed_trivial (a b : ℤ) (s : Finset Point) (B C : Frame p)
    {L : ℝ} (hl : 1 ≤ L) :
    ‖cross (square L) (F.signal a b s) B C‖ ≤ 9*L^2 := by
  refine (bounded_sum _ _ 1 fun x _ => ?_).trans (by rw [mul_one]; exact square_size hl)
  rw [norm_mul,norm_star]
  exact unit_mul (F.signal_bound _ _ _ _ _) (norm_nonneg _) (F.signal_bound _ _ _ _ _)

theorem crossed_distinct {a b : ℤ} {s : Finset Point} {B C : Frame p}
    {L M U : ℝ} (he : a*d + b*p = (1:ℤ)) (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hl : 1 ≤ L) (hu : ∀ i, size (F.l i) ≤ U)
    (hB : B.Fits M) (hC : C.Fits M) (hb : B.unblocked F.l) (hc : C.unblocked F.l)
    (hn : det B.dir C.dir ≠ 0) :
    ‖cross (square L) (F.signal a b s) B C‖ ≤
      9*L^2*cubeBound p r + 24*r*L*p*d*(2*U*M) := by
  have hn' : det C.dir B.dir ≠ 0 := by rw [det_swap]; exact neg_ne_zero.mpr hn
  rw [F.paired_cross]
  exact interlaced_sum hr hd (B.aligned hn hb) (C.aligned hn' hc)
    F.hf F.mirrored_small (F.multiplier_bound b B C) (ZMod.isPrimitive_stdAddChar p)
    (F.coefficient_ne he hk hn) ((B.domain_filled hs L).inter (C.domain_filled hs L))
    (fun _ hx => B.domain_sub _ _ (mem_inter.mp hx).1) hl
    (fun i => size_le.mp (hB.pull (hu i))) (fun i => size_le.mp (hC.pull (hu i)))

end Data

end Plane

end
end
end Complements
