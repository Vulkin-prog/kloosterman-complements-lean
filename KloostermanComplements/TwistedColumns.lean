module

public import KloostermanComplements.DyadicColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Apply the two-row column bound to a prescribed nonzero gap -/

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
open FreeNumerator (Segment Logs phase)
variable {x y : Point} {ω : Residue d → Residue d} {b₁ : Point → Point}

structure ColumnRange (Y Q N : ℝ) (d : ℕ) (k : ℤ) : Prop where
  large : 1 ≤ Y
  qlower : Y/Y^(1/1600:ℝ) ≤ Q
  qupper : Q ≤ Y^(1/1600:ℝ)*Y
  npositive : 0 ≤ N
  nupper : N ≤ Y^(1/1600:ℝ)*Y
  modulus : (d:ℝ) ≤ Y^(1/12:ℝ)
  nonzero : k ≠ 0
  freq : |(k:ℝ)| ≤ Y^(2-41/3200:ℝ)

def Columns (C : ℝ) : Prop :=
  ∀ {Y Q N : ℝ} {a e h : ℤ} {d : ℕ} [NeZero d] {F G : ℕ → ℂ},
    ColumnRange Y Q N d (a*e) → (∀ i, ‖F i‖ ≤ 1) → (∀ i, ‖G i‖ ≤ 1) →
    (∀ q ∈ box Q, ¬found q d h e → F q = 0) →
    ‖∑ q ∈ box Q, ∑ n ∈ box N,
        F q * G n * mainTerm q (target a q) n (slot q d h e)‖ ≤ C * Y^(2-1/100:ℝ)

theorem column_powers : ColumnBound 2 (1/1600) (1/12) (1/100) (41/3200) := by
  have he := proposition_2_1_stronger (r := 2) (by decide)
  norm_num [columnGain,invOrder] at he ⊢
  exact he

theorem Columns.exists_bound : ∃ C : ℝ, 0 < C ∧ Columns C := by
  obtain ⟨C,hC,H⟩ := column_powers
  refine ⟨C,hC,?_⟩
  intro Y Q N a e h d _ F G hR hF hG hzero
  let ω : Residue d → Residue d := completeRule (-1) 0
  obtain ⟨b,hb⟩ := full_rule (β := ω) (D := -1) (fun _ hx => rule_det _ _ hx)
  have hy := hR.large
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hR.qlower
  have he := H Y d (a*e) (-1) axes (pair F G) (residueWeight a h ω) ω b
    (fun x => ((b x).1:ℝ)/x.1) (dyad Q ×ˢ dyad N) hy hR.modulus
    (by have := abs_pos.mpr hR.nonzero; rw [mul_neg_one,abs_neg];omega)
    (by simpa using hR.freq)
    (fun i => (pair_axes i).1) (fun i => (pair_axes i).2.trans
      (Real.one_le_rpow hy (by norm_num))) (pair_small hF hG)
    (residueWeight_one a h ω) (dyads_filled ..)
    (dyads_square hq.le hR.npositive hR.qupper hR.nupper)
    (fun x hx => hb x (mem_visible.mp hx).2)
    (fun _ hx => first_observed hR.qlower hx _)
  rw [dyads_nat hq.le hR.npositive] at he
  refine le_trans (le_of_eq ?_) he
  refine congrArg norm (sum_congr rfl fun q hq' => sum_congr rfl fun n _ => ?_)
  have : NeZero q := ⟨(show 0 < q by exact_mod_cast hq.trans ((Model.mem_slab hq.le).mp hq').1).ne'⟩
  simp only [pair_value,vector,Int.toNat_natCast]
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    by_cases hz : found q d h e
    · obtain ⟨ha,hb'⟩ := hb _ (primitive_vector.mpr hn)
      rw [lift_phase hn ha hb' hz.spec.2]
      simp only [vector,Int.cast_natCast]
      ring
    rw [hzero q hq' hz]
    ring
  simp [hn,mainTerm,recPhase]

end Central

end
end
end Complements
