module

public import KloostermanComplements.BoxSifted
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvry
public import AffineGRH.New.Main

/-! # One, two or three sifted factors in the same range of moduli -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

/-- The box argument is independent of the narrow band in the prime theorem. -/
@[instance_reducible] def boxBand : Band := ⟨1/1000000, by norm_num, le_rfl⟩

/-- All three sides can have arbitrary relative lengths. The upper endpoint
of the range for Q is x^(0.500001). -/
theorem lemma_B_1_stronger (ha : a ≠ 0) (hA : 0 < A) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {Q : ℝ} {S I J K : Finset ℕ},
      low x B ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + 1/1000000) → S ⊆ moduli a Q →
      Factor x I → Factor x J → Factor x K → Interior x I J K →
      discrepancy a S I J K ≤ C * x / (log x)^A :=
  sifted_bound (band:=boxBand) (New.zeros_on_line New.grh) propFouvry_proved ha hA B

/-- Lemma B.1 at the level used in Section 12.
Use {1} for an absent coordinate and `sifted x l U` for a factor of H.
The upper bound x^0.41 for three sides is unnecessary. -/
theorem lemma_B_1 (ha : a ≠ 0) (hA : 0 < A) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {Q : ℝ} {I J K : Finset ℕ},
      low x B ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + 11/1000000000000000000) →
      Factor x I → Factor x J → Factor x K → Interior x I J K →
      discrepancy a (moduli a Q) I J K ≤ C * x / (log x)^A := by
  obtain ⟨C,hC,H⟩ := lemma_B_1_stronger ha hA B
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with x h hx Q I J K hlo hhi hi hj hk hb
  exact h hlo (hhi.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))) (Subset.refl _)
    hi hj hk hb

end
end Complements.RoughBox
