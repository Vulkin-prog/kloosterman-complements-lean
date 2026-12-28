module

public import KloostermanComplements.BoxSides
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SmallTypeIIPart2

/-! # Grouping two sides into one divisor-bounded coefficient -/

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

variable {P T Z : Side} {M : ℝ}

lemma side_lower (P : Side) : ∀ i ∈ P.set, 1 ≤ i :=
  fun _ hi => Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1)

lemma mild_to_real (hf : Mild 1 f) : DivisorBounded 1 f := by
  intro i hi
  simpa only [Real.rpow_one,pow_one] using hf i hi

lemma joined_bound (T Z : Side) (hg : Mild 1 g) (hh : Mild 1 h) :
    DivisorBounded 3 (restrictedConv T.set Z.set g h) := by
  have hj := divisorBounded_restrictedConv (by norm_num) (by norm_num)
    (side_lower T) (side_lower Z) (mild_to_real hg) (mild_to_real hh)
  norm_num at hj
  exact hj

lemma pair_inside (ht : T.Valid x) (hz : Z.Valid x) (hl : T.Live x ∨ Z.Live x) :
    ∀ j ∈ T.set, ∀ k ∈ Z.set,
        j*k ∈ dyadicIoc (T.scale*Z.scale) ∪ dyadicIoc (2*(T.scale*Z.scale)) := by
  intro j hj k hk
  obtain ⟨hlj,huj⟩ := ht.mem hj
  obtain ⟨hlk,huk⟩ := hz.mem hk
  have ht' := ht.pos
  have hz' := hz.pos
  have hlo : T.scale * Z.scale < ((j*k:ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    rcases hl with h | h
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h.low hj) hlk ht'.le (hz'.trans_le hlk)
    · exact (mul_lt_mul_of_pos_left (h.low hk) ht').trans_le
        (mul_le_mul_of_nonneg_right hlj (Nat.cast_nonneg _))
  have hhi : ((j*k:ℕ):ℝ) ≤ 2 * (2 * (T.scale * Z.scale)) := calc
    _ ≤ 2 * T.scale * (2 * Z.scale) := by rw [Nat.cast_mul]; gcongr
    _ = _ := by ring
  have h0 := (Nat.floor_lt (by positivity : 0 ≤ T.scale * Z.scale)).mpr hlo
  have h1 := Nat.le_floor hhi
  simp only [mem_union,dyadicIoc,mem_Ioc]
  omega

lemma disjoint_pair (M : ℝ) : Disjoint (dyadicIoc M) (dyadicIoc (2*M)) := by
  exact disjoint_left.mpr fun _ h h' => not_lt_of_ge (mem_Ioc.mp h).2 (mem_Ioc.mp h').1

def folded (a : ℤ) (q : ℕ) (I : Finset ℕ) (f γ : ℕ → ℂ) (M : ℝ) : ℂ :=
  ∑ u ∈ dyadicIoc M, γ u * ∑ i ∈ I, f i * apWeightC a q (u*i)

def dyad_sum (a : ℤ) (S I : Finset ℕ) (f γ : ℕ → ℂ) (M : ℝ) : ℝ :=
  ∑ q ∈ S, ‖folded a q I f γ M‖

lemma folding (ht : T.Valid x) (hz : Z.Valid x) (hl : T.Live x ∨ Z.Live x) :
    vol a q I T.set Z.set f g h =
      folded a q I f (restrictedConv T.set Z.set g h) (T.scale*Z.scale) +
      folded a q I f (restrictedConv T.set Z.set g h) (2 * (T.scale*Z.scale)) := by
  rw [rotate]
  unfold folded
  rw [← sum_union (disjoint_pair _),← sum_mul_eq_sum_restrictedConv (w := fun u =>
    ∑ i ∈ I, f i * apWeightC a q (u*i)) (pair_inside ht hz hl)]
  unfold vol
  simp only [mul_sum,mul_assoc]
  rfl

lemma dyad_bound (ht : T.Valid x) (hz : Z.Valid x) (hl : T.Live x ∨ Z.Live x) :
    total a S I T.set Z.set f g h ≤
      dyad_sum a S I f (restrictedConv T.set Z.set g h) (T.scale*Z.scale) +
      dyad_sum a S I f (restrictedConv T.set Z.set g h) (2 * (T.scale*Z.scale)) := by
  unfold total dyad_sum
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => (congrArg norm (folding ht hz hl)).le.trans (norm_add_le _ _)

end
end Complements.RoughBox
