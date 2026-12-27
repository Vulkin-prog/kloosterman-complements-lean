module

public import KloostermanComplements.BandTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fully explicit weighted estimate before choosing the prime -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p d r : ℕ}

namespace Data
variable (F : Data d r) [NeZero d] [Fact p.Prime]

variable {S U T V W : ℝ} {s : Finset Point}

def envelope (p r n : ℕ) (W S T V K : ℝ) :=
  ((n:ℝ)+1) * (20736*π*K*W^2*S^2/T^2 +
    (parallelTerm p W (W^n) S + nonparallelTerm W S V)) +
    (r + 9*p/(W^n)^2)*(36*S^2/p)

/-- All constants are explicit. U controls the original coefficients, T
controls separation, S is the radius of the original box. -/
theorem finite_complement (hr : 0 < r)
    (hd : (d:ZMod p) ≠ 0) (hk : ((F.k*F.D:ℤ):ZMod p) ≠ 0)
    (hs : Filled s) (hS : (p:ℝ) ≤ S) (hu : ∀ i, size (F.l i) ≤ U)
    (hu' : U < (p:ℝ)) (h₀ : ∀ i, F.l i ≠ 0)
    (ht : 0 < T) (ho : ∀ v ∈ visible s, Observed T (F.o v) v) (hs' : s ⊆ square S)
    (hv : 0 ≤ V) (hv' : 9*cubeBound p r + 24*r*d*U*p^2/S ≤ V^2)
    (hw : 1 ≤ W) (n : ℕ) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ envelope p r n W S T V |((F.k*F.D:ℤ):ℝ)| := by
  have hc : d.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (mt (ZMod.natCast_eq_zero_iff d p).mpr hd)).symm
  obtain ⟨a,b,he⟩ := hc.isCoprime
  have hl (i : Fin r) : red p (perp (F.l i)) ≠ 0 := by
    intro hz
    have hl := red_inj_at_zero
      ((size_perp _).le.trans_lt ((hu i).trans_lt hu')) hz
    exact h₀ i (by simpa [perp,Prod.ext_iff,and_comm] using hl)
  have hw' : 0 ≤ W := by linarith
  refine Frame.combine n hw hS hs' hl F.term (fun v _ => F.term_bound v) ?_
  intro J hj hJ t hf
  refine (F.band_bound he hr hd hk hs hS hu hw' hj hf hv hv' ht ho hs').trans ?_
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hJ 5) (by positivity))
      (sq_nonneg _)) (Real.sqrt_nonneg _)

end Data

end Plane

end
end
end Complements
