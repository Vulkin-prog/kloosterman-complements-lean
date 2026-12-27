module

public import KloostermanComplements.FaceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a compatible pair to a trial on three independent rows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}

def faceLaw (hd : Detection h M N S Z Q r q) (hl : Localized M N S V) (hu : UnitBound V) :
    Law (ZMod p) M Z 0 where
  wt i := wt V i
  arg _ ξ := q*frac ξ
  pos _ _ _ := wt_nn _ _ _
  finite _ _ := hasSum_fintype _ |>.summable
  mass i _ := by rw [tsum_fintype];exact row_mass hu i
  window i hi ξ hw := by
    have he : row V i ξ ≠ 0 := by intro hf;simp [wt,hf] at hw
    have hj := (hl _ _ he).2
    rw [height_eq hi hd.mp hd.hh] at hj
    exact hd.scaled hj

def miss (M Z : ℝ) (q : ℤ) (a x y : ℤ) (α ξ ζ : ZMod p) :=
  trial Z (Z/M) (Z^47/M^2) 0 a (q*frac α) x y (q*frac ξ) (q*frac ζ)

theorem detect (hd : Detection h M N S Z Q r q) (hl : Localized M N S V)
    (ha : live V m A) (hb : live V (reflected m) B) (hc : compatible r s t q k l A B) :
    1 ≤ miss M Z q (height m.1.1) (height m.2.1) (height m.2.2) A.1.1 A.2.1 A.2.2 +
      flag (regularArc M N S Q A.2.2) := by
  obtain ⟨hy,hw⟩ := hl _ _ ha.2.2.2
  obtain ⟨hi,hb'⟩ := hl _ _ hb.2.1
  have he := unwrap hd.mp hd.hh (reflected_side m) (hl _ _ ha.1).1 (hl _ _ ha.2.2.1).1 hy
  have hf := hc.2.1
  rw [first_face hc.1] at hf
  have hg := hd.gate he hi hb' hf
  unfold miss trial excluded
  by_cases hs : Simple Z (Z^47/M^2) (q*frac A.2.2)
  · simp [flag,hs,hd.recognize hy hw hs]
  simp [flag,hg,hs]
  exact (flag_le _).1

def single (M N S Q : ℝ) (V : Cylinder h p → ℂ) (y : ℤ) :=
  ∑ ζ, wt V y ζ * flag (regularArc M N S Q ζ)

def triple (M Z : ℝ) (q : ℤ) (V : Cylinder h p → ℂ) (a x y : ℤ) :=
  ∑ α, wt V a α * ∑ ξ, wt V x ξ * ∑ ζ, wt V y ζ * miss M Z q a x y α ξ ζ

omit [NeZero h] in
theorem single_nn : 0 ≤ single M N S Q V y :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nn ..) (flag_le _).1

omit [NeZero h] in
theorem triple_nn : 0 ≤ triple M Z q V a x y :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nn ..) (sum_nonneg fun _ _ =>
    mul_nonneg (wt_nn ..) (sum_nonneg fun _ _ => mul_nonneg (wt_nn ..) trial_unit.1))

omit [NeZero h] in
theorem all_trials (hd : Detection h M N S Z Q r q) (hl : Localized M N S V) (hu : UnitBound V) :
    ∑ a ∈ dyad M, ∑ x ∈ dyad M, ∑ y ∈ dyad M, triple M Z q V a x y ≤ 2*M^3/(4*Z) := by
  let W := faceLaw hd hl hu
  refine le_trans (le_of_eq ?_) (triple_bound W W W (le_refl 4) hd.hz hd.hm le_rfl)
  unfold W
  simp only [tripleMass,pairMean,Law.mean,tsum_fintype,faceLaw,triple,miss]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm]

end Spectrum

end
end
end Complements
