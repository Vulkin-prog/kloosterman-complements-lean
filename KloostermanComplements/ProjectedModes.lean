module

public import KloostermanComplements.ModelWindows
public import FreeNumerator.TransferSplit
public import BilinearSampling.ShortCount
public import PrimeVariance.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection of a single residue class onto the small conductors -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}

def projected (q : ℕ) (W : ℝ) (c n j : ℕ) :=
  FreeNumerator.Conduct.project (pool (upto W) q) (zeta c n) j

def mainTerm (q c n j : ℕ) := recPhase q ((c:ZMod q)*j) n

def stripped (q : ℕ) (W : ℝ) (c n j : ℕ) :=
  mainTerm q c n j - projected q W c n j

variable [NeZero q]

theorem projected_formula (q c m n : ℕ) [NeZero q] (W : ℝ) :
    ∑ j ∈ range q, conj (ray q j m) * projected q W c n j =
      (q:ℂ) * (q.totient:ℂ)⁻¹ *
        ∑ χ : DC q with (χ.conductor:ℝ) ≤ W, zeta c (m*n) χ :=
  FreeNumerator.Conduct.small_conductor W c m n

theorem stripped_formula (hc : c.Coprime q) (W : ℝ) (m n : ℕ) :
    ∑ j ∈ range q, conj (ray q j m) * stripped q W c n j =
      (q:ℂ) * chiDelta W q c (m*n) := by
  simp only [stripped,mul_sub,sum_sub_distrib]
  rw [projected_formula,chiDelta,mul_sub,← mul_assoc,← FreeNumerator.Conduct.congruence hc]
  rfl

theorem small_mode (hc : c.Coprime q) (hj : (denom q j:ℝ) ≤ W) (n : ℕ) :
    stripped q W c n j = 0 := by
  rw [stripped,mainTerm,← complete hc,projected,low_diff _ hj]
  refine sum_eq_zero fun χ h => ?_
  have he := (FreeNumerator.Conduct.in_window
    (Nat.pos_of_ne_zero χ.conductor_ne_zero)).mp (mem_pool.mp h)
  exact (not_lt.mpr he.2 he.1).elim

theorem mem_short (χ : DC q) : χ ∈ pool (upto W) q ↔ (χ.conductor:ℝ) ≤ W := by
  rw [mem_pool,mem_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero)]

theorem short_square (hW : 0 ≤ W) (c n : ℕ) :
    ∑ χ ∈ pool (upto W) q, ‖zeta c n χ‖^2 ≤ W^2 := by
  have he : pool (upto W) q = Sampling.shortList q W := by
    ext χ
    simp only [mem_short,Sampling.shortList,mem_filter,mem_univ,true_and]
  rw [he]
  refine le_trans ?_ (Sampling.shortList_sq q hW)
  calc
    _ ≤ ∑ _ ∈ Sampling.shortList q W, (1:ℝ)^2 := by
      refine sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [zeta,norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (χ.norm_le_one _)
    _ = _ := by simp

end Central

end
end
end Complements
