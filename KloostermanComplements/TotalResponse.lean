module

public import KloostermanComplements.TwistedColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dyadic response in one fixed class and its polar decomposition -/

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

def moduli (a : ℤ) (Q : ℝ) := (box Q).filter fun q : ℕ => IsCoprime (q:ℤ) a

def total (a : ℤ) (Q : ℝ) (F : ℕ → ℂ) := ∑ q ∈ moduli a Q, ‖F q‖

def entry (a : ℤ) (W : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ) (q : ℕ) :=
  ∑ n ∈ I, G n * ∑ m ∈ J, F m * chiDelta W q (target a q) (m*n)

def discrepancy (a : ℤ) (W Q : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ) :=
  total a Q (entry a W I J F G)

theorem inside (h : 0 ≤ M) : i ∈ box M ↔ M < i ∧ (i:ℝ) ≤ 2*M :=
  Model.mem_slab h

theorem box_len (h : 0 ≤ M) : ((box M).card:ℝ) ≤ 2*M := Model.slab_size h

theorem in_box (hi : i ∈ box M) : 0 < i :=
  Nat.zero_lt_of_lt (mem_Ioc.mp hi).1

theorem to_box (hi : i ∈ moduli a M) : i ∈ box M := (mem_filter.mp hi).1

theorem moduli_size (a : ℤ) (hq : 0 ≤ Q) : ((moduli a Q).card:ℝ) ≤ 2*Q :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans (box_len hq)

theorem total_le (a : ℤ) (hq : 0 ≤ Q) (hL : 0 ≤ L)
    (hf : ∀ q ∈ moduli a Q, ‖F q‖ ≤ L) : total a Q F ≤ 2*Q*L := by
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (moduli_size a hq) hL

theorem total_split {H : ℕ → ℂ} (hh : ∀ q ∈ moduli a Q, H q = F q + G q) :
    total a Q H ≤ total a Q F + total a Q G := by
  rw [total,total,total,← sum_add_distrib]
  exact sum_le_sum fun q hq => by rw [hh q hq];exact norm_add_le ..

theorem total_diff (a : ℤ) (Q : ℝ) (F G : ℕ → ℂ) :
    total a Q F ≤ total a Q G + total a Q (fun q => F q-G q) :=
  total_split fun _ _ => by ring

theorem total_polar (a : ℤ) (Q : ℝ) (F : ℕ → ℂ) :
    ∃ b : ℕ → ℂ, (∀ q, ‖b q‖ ≤ 1) ∧ total a Q F = ‖∑ q ∈ box Q, b q * F q‖ := by
  let b := fun q : ℕ => if IsCoprime (q:ℤ) a then polar (F q) else 0
  refine ⟨b,fun q => ?_,?_⟩
  · unfold b
    split
    · exact polar_norm _
    simp
  have he : (∑ q ∈ box Q, b q * F q) = ((total a Q F:ℝ):ℂ) := by
    simp only [b,ite_mul,zero_mul,polar_apply,total,moduli,sum_filter,Complex.ofReal_sum,
      apply_ite Complex.ofReal,Complex.ofReal_zero]
  have hn : 0 ≤ total a Q F := sum_nonneg fun _ _ => norm_nonneg _
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

theorem total_sum (a : ℤ) (Q : ℝ) (s : Finset ι) (V : ι → ℕ → ℂ) :
    total a Q (fun q => ∑ i ∈ s, V i q) ≤ ∑ i ∈ s, total a Q (V i) := by
  unfold total
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

end Central

end
end
end Complements
