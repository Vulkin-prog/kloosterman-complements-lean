module

public import KloostermanComplements.PrimeErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multipliers in a fixed, possibly negative, residue class -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace RoughBox
open Filter
open scoped BigOperators

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}

def Δ (a : ℤ) (q n : ℕ) : ℝ :=
  (if (q:ℤ) ∣ (n:ℤ)-a then 1 else 0) -
    (if n.Coprime q then 1/(q.totient:ℝ) else 0)

def weight (a : ℤ) (q n : ℕ) : ℂ := Δ a q n

lemma unit_cast (ha : q.Coprime a.natAbs) : IsUnit (a : ZMod q) := by
  have h := (ZMod.isUnit_iff_coprime _ _).mpr ha.symm
  rw [← Int.cast_natCast, Int.natCast_natAbs] at h
  rcases le_total 0 a with ha' | ha'
  · rwa [abs_of_nonneg ha'] at h
  · rw [abs_of_nonpos ha', Int.cast_neg] at h
    simpa using h

lemma class_cast (q n : ℕ) (a : ℤ) :
    (q:ℤ) ∣ (n:ℤ)-a ↔ (a:ZMod q) = n := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast]

lemma class_coprime (ha : q.Coprime a.natAbs) (hd : (q:ℤ) ∣ (n:ℤ)-a) :
    n.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime, ← (class_cast q n a).mp hd]
  exact unit_cast ha

lemma weight_nonunit (ha : q.Coprime a.natAbs) (hd : ¬d.Coprime q) (n : ℕ) :
    weight a q (d*n) = 0 := by
  have h : ¬(d*n).Coprime q := fun H => hd (Nat.coprime_mul_iff_left.mp H).1
  have hn : ¬(q:ℤ) ∣ ((d*n:ℕ):ℤ)-a := fun H => h (class_coprime ha H)
  unfold weight Δ
  rw [ite_eq_right_iff.mpr (fun hh => (hn hh).elim), ite_eq_right_iff.mpr (fun hh => (h hh).elim)]
  simp

lemma scale_class (hq : 0 < q) (ha : q.Coprime a.natAbs) (hd : d.Coprime q) :
    ∃ r : ℕ, r.Coprime q ∧ ∀ n : ℕ, (q:ℤ) ∣ ((d*n:ℕ):ℤ)-a ↔ n%q = r%q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let w := ZMod.unitOfCoprime d hd
  let u := (↑w⁻¹ : ZMod q) * a
  refine ⟨u.val, ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact w⁻¹.isUnit.mul (unit_cast ha)
  · intro n
    rw [class_cast, Nat.cast_mul, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val, @eq_comm _ (n:ZMod q)]
    exact (w.inv_mul_eq_iff_eq_mul).symm

def reduced (q : ℕ) := (range q).filter (fun b => q.Coprime b)

lemma mem_reduced (hq : 0 < q) (n : ℕ) : n%q ∈ reduced q ↔ n.Coprime q := by
  rw [reduced, mem_filter, mem_range, and_iff_right (Nat.mod_lt n hq), Nat.coprime_comm,
    Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm q n]

lemma card_reduced (q : ℕ) : (reduced q).card = q.totient :=
  (Nat.totient_eq_card_coprime q).symm

def cell (q r n : ℕ) : ℝ := if n%q = r%q then 1 else 0

lemma sum_cell (hq : 0 < q) (n : ℕ) :
    ∑ r ∈ reduced q, cell q r n = if n.Coprime q then 1 else 0 := by
  calc
    _ = ∑ r ∈ reduced q, if n%q = r then (1:ℝ) else 0 := by
      refine sum_congr rfl fun r hr => ?_
      rw [cell, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
    _ = _ := by simp only [sum_ite_eq, mem_reduced hq]

lemma centered_cell (hq : 0 < q) (ha : q.Coprime a.natAbs) (hd : d.Coprime q) :
    ∃ r : ℕ, r.Coprime q ∧ ∀ n : ℕ, Δ a q (d*n) =
      (∑ b ∈ reduced q, (cell q r n - cell q b n)) / q.totient := by
  obtain ⟨r, hr, h⟩ := scale_class hq ha hd
  refine ⟨r,hr,fun n => ?_⟩
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_reduced, sum_cell hq, Δ, cell]
  have hc : (d*n).Coprime q ↔ n.Coprime q := Nat.coprime_mul_iff_left.trans (and_iff_right hd)
  simp only [h, hc]
  split_ifs <;> field_simp <;> ring

def count (q r : ℕ) (I J K : Finset ℕ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, cell q r (i*j*k)

def disc (a : ℤ) (q d : ℕ) (I J K : Finset ℕ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, weight a q (d*(i*j*k))

lemma disc_bound (hq : 0 < q) (ha : q.Coprime a.natAbs) (d : ℕ) (hB : 0 ≤ B)
    (h : ∀ r s : ℕ, r.Coprime q → s.Coprime q → |count q r I J K - count q s I J K| ≤ B) :
    ‖disc a q d I J K‖ ≤ B := by
  by_cases hd : d.Coprime q
  case neg => simpa [disc,weight_nonunit ha hd] using hB
  obtain ⟨r,hr,he⟩ := centered_cell hq ha hd
  have heq : disc a q d I J K =
      (((∑ s ∈ reduced q, (count q r I J K - count q s I J K)) / q.totient : ℝ) : ℂ) := by
    unfold disc weight count
    simp_rw [he, ← Complex.ofReal_sum, ← sum_div, ← sum_sub_distrib]
    congr 2
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [heq, Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (s := reduced q) (g := fun _ => B)
    (fun s hs => h r s hr (mem_filter.mp hs).2.symm)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_reduced,mul_comm]

/-- Comparison of two reduced classes on a rectangular product. -/
def Comparison (C : ℝ) : Prop :=
  ∀ X q l U m V n W : ℕ, 2 ≤ X → 1 ≤ q → (q:ℝ) ≤ (X:ℝ)^(101/200:ℝ) →
    U*V*W ≤ X → ∀ r s : ℕ, r.Coprime q → s.Coprime q →
      |count q r (Ioc l U) (Ioc m V) (Ioc n W) - count q s (Ioc l U) (Ioc m V) (Ioc n W)| ≤
        C*(X:ℝ)^(493/1000:ℝ)

/-- No condition on the multiplier and no lower bound for the side lengths. -/
theorem Comparison.bound (h : Comparison C) (hC : 0 ≤ C) (hN : 2 ≤ N)
    (hq : 0 < q) (ha : q.Coprime a.natAbs) (hQ : (q:ℝ) ≤ (N:ℝ)^(101/200:ℝ))
    {U V W : ℕ} (hprod : U*V*W ≤ N) (d l m n : ℕ) :
    ‖disc a q d (Ioc l U) (Ioc m V) (Ioc n W)‖ ≤ C*(N:ℝ)^(493/1000:ℝ) :=
  disc_bound hq ha d (by positivity) (h N q l U m V n W hN hq hQ hprod)

end RoughBox

end
end
end Complements
