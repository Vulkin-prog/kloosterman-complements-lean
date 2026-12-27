module

public import KloostermanComplements.MellinSplit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform envelope for the low part of any Mellin expansion -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

open MeasureTheory

variable {ι : Type*}
variable {e : Expansion p R A K Q T ι} {s : ℕ → ι → Set ℝ}

theorem Expansion.full_bound (b : Budget p R A K Q T)
    (e : Expansion p R A K Q T ι) (z : ZMod p) : ‖e.full z‖ ≤ Q^2 := by
  have he : Selection e (fun _ _ => True) (fun _ _ => window T) :=
    ⟨fun _ _ _ _ => measurableSet_Icc,fun _ _ _ _ => Set.Subset.rfl,by simp⟩
  exact he.family.bound b z

theorem low_covered (b : Budget p R A K Q T) (hz : 1 ≤ Z)
    (hr : R^2 ≤ p) (h : Selection e (small Z) s) :
    Covers (e.part s) (envelope R Z (K+7*Z*A) Q Q) := by
  have he := h.family
  have hq := zero_lt_one.trans_le b.norm
  have hp := zero_lt_one.trans_le hz
  have ha := zero_lt_one.trans_le b.scale
  have hk := b.jump
  refine covers_sum ?_ hp.le (by positivity) hq.le
    (fun m hm => b.divisors m (mem_Icc.mpr
      ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans hr⟩))
  intro l hl a B hB hb
  have : NeZero l := ⟨(show 0 < l from (mem_Icc.mp hl).1).ne'⟩
  refine he l hl a B hB ?_
  rintro f ⟨d,hd,χ,t,V,hw,hχ,hv,_,_,ht,rfl⟩
  exact hb _ (piece_low hv hχ hw ht.1 ht.2)

theorem low_price (ha : 1 ≤ A) (hk : K ≤ Q) (hA : A ≤ Q) (hz : 1 ≤ Z) :
    2+2*(K+7*Z*A) ≤ 18*Z*Q := by
  have hq := ha.trans hA
  have he := le_mul_of_one_le_left (zero_le_one.trans hq) hz
  have hf := mul_le_mul_of_nonneg_left hA (zero_le_one.trans hz)
  linarith

theorem low_bill (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hr : R^2 ≤ p)
    (hp : (18*Z*Q)*(R:ℝ)^12 ≤ p) :
    bill (p := p) (envelope R Z (K+7*Z*A) Q Q) ≤ 4608*Q^12*Z^3 := by
  have hq := zero_lt_one.trans_le b.norm
  have hu := zero_lt_one.trans_le hz
  have ha := zero_lt_one.trans_le b.scale
  have hk := b.jump
  have hs := low_price b.scale b.weight b.start hz
  have hR : 0 < R := b.range
  have hR' : 1 ≤ ((R^2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ R^2 from pow_pos hR 2)
  have he : 1+log (R^2:ℕ) ≤ Q := le_trans
    (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hR') (Nat.cast_le.mpr hr))) b.logs
  have hn : 0 ≤ 1+log (R^2:ℕ) := by linarith [Real.log_nonneg hR']
  have hl : (1+log (R^2:ℕ))^3+1 ≤ 2*Q^3 := by
    linarith [pow_le_pow_left₀ hn he 3,one_le_pow₀ b.norm (n := 3)]
  refine (envelope_bill hR (by positivity : 0 ≤ K+7*Z*A)
    ((mul_le_mul_of_nonneg_right hs (by positivity)).trans hp) Z Q Q).trans ?_
  calc
    _ ≤ 128*Z^2*Q^4*Q^4*(18*Z*Q)*(2*Q^3) := by gcongr
    _ = _ := by ring

end Mellin

end
end
end Complements
