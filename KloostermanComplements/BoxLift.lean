module

public import KloostermanComplements.BoxSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisor sums on a subinterval -/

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
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

def part (D n : ℕ) := n.divisors.filter (· ≤ D)

def lift (D : ℕ) (α f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ part D n, α d * f (n/d)

lemma mem_part (hn : 0 < n) : d ∈ part Y n ↔ d ∈ Icc 1 Y ∧ d ∣ n := by
  rw [part, mem_filter, Nat.mem_divisors, mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn,h.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2,hn.ne'⟩,h.1.2⟩⟩

lemma remap {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (l U Y : ℕ) :
    (∑ i ∈ Ioc l U, ∑ d ∈ part Y i, F d (i/d)) =
      ∑ d ∈ Icc 1 Y, ∑ j ∈ Ioc (l/d) (U/d), F d j := by
  calc
    _ = ∑ i ∈ Ioc l U, ∑ d ∈ Icc 1 Y, if d ∣ i then F d (i/d) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      rw [mem_part hi',mem_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd' : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_filter]
      refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        obtain ⟨hi,hdi⟩ := mem_filter.mp hi
        rw [mem_Ioc, Nat.div_lt_iff_lt_mul hd', Nat.le_div_iff_mul_le hd',
          Nat.div_mul_cancel hdi]
        exact mem_Ioc.mp hi
      · intro j hj
        rw [mem_filter,mem_Ioc,mul_comm]
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
        exact ⟨⟨(Nat.div_lt_iff_lt_mul hd').mp h₁,(Nat.le_div_iff_mul_le hd').mp h₂⟩,
          dvd_mul_left d j⟩
      · exact fun _ hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
      · exact fun _ _ => Nat.mul_div_cancel_left _ hd'

lemma lift_expand (Y l U : ℕ) (α f w : ℕ → ℂ) :
    (∑ i ∈ Ioc l U, lift Y α f i * w i) =
      ∑ d ∈ Icc 1 Y, α d * ∑ j ∈ Ioc (l/d) (U/d), f j * w (d*j) := by
  simp only [lift,sum_mul,mul_sum]
  rw [← remap (fun d j => α d * (f j * w (d*j))) l U Y]
  refine sum_congr rfl fun i _ => sum_congr rfl fun d hd => ?_
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_filter.mp hd).1).1,mul_assoc]

lemma lift_sub (Y : ℕ) (α f g : ℕ → ℂ) :
    lift Y α (f - g) = lift Y α f - lift Y α g := by
  ext n
  simp only [lift,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma lift_norm (hα : ∀ i, ‖α i‖ ≤ 1) (f : ℕ → ℂ) (Y n : ℕ) :
    ‖lift Y α f n‖ ≤ ∑ d ∈ part Y n, ‖f (n/d)‖ := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun d _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hα d)

lemma lift_one (hY : 1 ≤ Y) (α f : ℕ → ℂ) : lift Y α f 1 = α 1 * f 1 := by
  simp [lift,part,filter_singleton,hY]

def Mild (k : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n.divisors.card : ℝ)^k

lemma Mild.lifted {k : ℕ} (hf : Mild k f) (hα : ∀ i, ‖α i‖ ≤ 1) (Y : ℕ) :
    Mild (k+1) (lift Y α f) := by
  intro n hn
  apply (lift_norm hα f Y n).trans
  calc
    _ ≤ ∑ _ ∈ n.divisors, (n.divisors.card:ℝ)^k := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans ?_
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hdn,hn0⟩ := Nat.mem_divisors.mp hd
      exact (hf _ (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_mem_divisors hd))).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
          (card_le_card (Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hdn)))) _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,pow_succ',mul_comm]

end RoughBox

end
end
end Complements
