module

public import Windows.Divisors
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime-counting errors for one fixed residue class -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FixedPrime
open Filter
open scoped ArithmeticFunction BigOperators

variable {a : ℤ} {q m n i j N : ℕ} {S : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ} {F G : ℝ → ℕ → ℝ}

def classes (a : ℤ) (Q : ℝ) :=
  (Icc 1 ⌊Q⌋₊).filter (fun q => q.Coprime a.natAbs)

def primes (y : ℝ) := (Icc 1 ⌊y⌋₊).filter Nat.Prime

def piAP (a : ℤ) (y : ℝ) (q : ℕ) : ℝ :=
  ((primes y).filter (fun p : ℕ => (q:ℤ) ∣ (p:ℤ)-a)).card

def piError (a : ℤ) (y : ℝ) (q : ℕ) :=
  piAP a y q - (primes y).card / (q.totient:ℝ)

def thetaAP (a : ℤ) (y : ℝ) (q : ℕ) :=
  ∑ p ∈ (primes y).filter (fun p : ℕ => (q:ℤ) ∣ (p:ℤ)-a), log p

def psiAP (a : ℤ) (y : ℝ) (q : ℕ) :=
  ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n : ℕ => (q:ℤ) ∣ (n:ℤ)-a), Λ n

/-- Subtract the continuous main term. -/
def error (F : ℝ → ℕ → ℝ) (y : ℝ) (q : ℕ) := F y q - y / (q.totient:ℝ)

/-- The supremum over *real* endpoints is taken separately for each modulus. -/
def supError (G : ℝ → ℕ → ℝ) (X : ℝ) (q : ℕ) :=
  sSup ((fun y => |G y q|) '' Set.Icc 2 X)

def Maximal (a : ℤ) (b : ℝ) (G : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
    ∑ q ∈ classes a (X^b), supError G X q ≤ C*X/(log X)^A

def FixedEnd (a : ℤ) (b : ℝ) (G : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Q : ℝ, 1 ≤ Q → Q ≤ X^b → ∑ q ∈ classes a Q, |G X q| ≤ C*X/(log X)^A

theorem classes_sub (h : Q ≤ X) : classes a Q ⊆ EHWindow.moduli X := by
  intro q hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hp := Nat.floor_pos.mp (hl.trans hu)
  exact EHWindow.mem_moduli.mpr ⟨hl,(Nat.cast_le.mpr hu).trans
    ((Nat.floor_le (zero_le_one.trans hp)).trans h)⟩

theorem class_card (h : 0 ≤ Q) : ((classes a Q).card:ℝ) ≤ Q := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le h

theorem class_cost (hx : 1 ≤ X) (h : Q ≤ X) :
    ∑ q ∈ classes a Q, 1/(q.totient:ℝ) ≤ (1+log X)^2 :=
  EHWindow.φ_sum_le hx (classes_sub h)

theorem costs (hx : 1 ≤ log X) (h : Q ≤ X) :
    ∑ q ∈ classes a Q, 1/(q.totient:ℝ) ≤ 4*(log X)^2 := by
  by_cases hp : 1 ≤ X
  · exact (class_cost hp h).trans (by nlinarith)
  · have hs : classes a Q = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      obtain ⟨hl,hu⟩ := EHWindow.mem_moduli.mp (classes_sub h hq)
      exact hp ((show (1:ℝ) ≤ q by exact_mod_cast hl).trans hu)
    rw [hs,sum_empty]
    positivity

theorem psi_mono (a : ℤ) (q : ℕ) : Monotone (fun y => psiAP a y q) := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono hxy)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem theta_mono (a : ℤ) (q : ℕ) : Monotone (fun y => thetaAP a y q) := by
  intro x y hxy
  refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
    (filter_subset_filter Nat.Prime (Icc_subset_Icc le_rfl (Nat.floor_mono hxy)))) ?_
  intro n hn _
  have := (mem_filter.mp (mem_filter.mp hn).1).2
  exact log_nonneg (by exact_mod_cast this.one_le)

theorem psi_zero (a : ℤ) (q : ℕ) : psiAP a 0 q = 0 := by simp [psiAP]
theorem theta_zero (a : ℤ) (q : ℕ) : thetaAP a 0 q = 0 := by simp [thetaAP,primes]

theorem as_interval (n : ℕ) : Ioc 0 n = Icc 1 n := by ext; simp; omega

theorem theta_all (x : ℝ) : Chebyshev.theta x = ∑ n ∈ primes x, log n := by
  rw [Chebyshev.theta,as_interval,primes]

theorem psi_all (x : ℝ) : Chebyshev.psi x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
  rw [Chebyshev.psi,as_interval]

end FixedPrime

end
end
end Complements
