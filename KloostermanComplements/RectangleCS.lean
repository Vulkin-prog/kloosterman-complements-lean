module

public import BilinearSampling.CubeDerivatives
import Mathlib.Tactic.Ring

/-! # Cauchy–Schwarz for functions missing one coordinate -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

/-!
Adapted from OpenAI's Quasipolynomial Bounds for Arithmetic Progressions
at 0a7d702ba75db81ba09de7600adeefcd637588c1 via the port in affine-elliott-lean.
Apache-2.0. See NOTICE for source paths and revisions. The moment here
uses recursion over the number of coordinates.
-/

namespace Rectangles
open Sampling.Cubes
open scoped BigOperators

theorem square_norm_mean_eq_cross_re {H : Type*} [Fintype H] (v : H → ℂ) :
    ‖𝔼 h, v h‖ ^ 2 = (𝔼 h, 𝔼 k, v h * star (v k)).re := by
  rw [← Fintype.expect_mul_expect, expect_star, mul_star_re_eq_norm_sq]

theorem mean_square_family_eq_cross_re {H Ω : Type*} [Fintype H] [Fintype Ω]
    (v : H → Ω → ℂ) :
    (𝔼 x, ‖𝔼 h, v h x‖ ^ 2) = (𝔼 h, 𝔼 k, 𝔼 x, v h x * star (v k x)).re := by
  simp_rw [square_norm_mean_eq_cross_re]
  rw [← expect_re, Finset.expect_comm]
  congr 1
  apply Finset.expect_congr rfl
  intro h _
  exact Finset.expect_comm _ _ _

theorem finite_family_cauchy_schwarz_re {H Ω : Type*} [Fintype H] [Fintype Ω]
    [Nonempty Ω] (B : Ω → ℂ) (v : H → Ω → ℂ) {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) :
    ‖𝔼 x, B x * (𝔼 h, v h x)‖ ^ 2 ≤
      M ^ 2 * (𝔼 h, 𝔼 k, 𝔼 x, v h x * star (v k x)).re := by
  have hcs := norm_expect_mul_star_sq_le B (fun x => star (𝔼 h, v h x))
  simp only [star_star, norm_star] at hcs
  have hBM : (𝔼 x, ‖B x‖ ^ 2) ≤ M ^ 2 :=
    (Finset.expect_le_expect (fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).trans_eq (Fintype.expect_const _)
  rw [← mean_square_family_eq_cross_re]
  exact hcs.trans (mul_le_mul_of_nonneg_right hBM
    (Finset.expect_nonneg (fun x _ => sq_nonneg _)))

theorem expect_empty_tuple {X : Fin 0 → Type*} [∀ i, Fintype (X i)]
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = F (fun i => Fin.elim0 i) := by
  calc
    (𝔼 x, F x) = 𝔼 _x : ∀ i, X i, F (fun i => Fin.elim0 i) := by
      apply Finset.expect_congr rfl
      intro x _
      congr 1
      exact Subsingleton.elim _ _
    _ = _ := Fintype.expect_const _

theorem expect_pow_two_pow_le {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x)^(2^n) ≤ 𝔼 x, (f x)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    calc
      ((𝔼 x, f x)^(2^n))^2 ≤ (𝔼 x, (f x)^(2^n))^2 :=
        pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg (fun x _ => hf x)) _) ih 2
      _ ≤ 𝔼 x, ((f x)^(2^n))^2 := expect_square_le _

theorem expect_double_pow_two_pow_le {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (n : ℕ) (f : X → Y → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    (𝔼 x, 𝔼 y, f x y)^(2^n) ≤ 𝔼 x, 𝔼 y, (f x y)^(2^n) := by
  apply (expect_pow_two_pow_le n (fun x => 𝔼 y, f x y)
    (fun x => Finset.expect_nonneg (fun y _ => hf x y))).trans
  exact Finset.expect_le_expect (fun x _ => expect_pow_two_pow_le n (f x) (hf x))

def MissesBoxCoordinate {n : ℕ} {X : Type*} (U : (Fin n → X) → ℂ) (i : Fin n) : Prop :=
  ∀ x a, U (Function.update x i a) = U x

theorem missesBoxCoordinate_head {n : ℕ} {X : Type*}
    {U : (Fin (n + 1) → X) → ℂ} (hU : MissesBoxCoordinate U 0)
    (a b : X) (x : Fin n → X) : U (Fin.cons a x) = U (Fin.cons b x) := by
  simpa only [Fin.update_cons_zero] using hU (Fin.cons b x) a

noncomputable def boxTailPhase {n : ℕ} {X : Type*}
    (F : (Fin (n + 1) → X) → ℂ) (a b : X) (x : Fin n → X) : ℂ :=
  F (Fin.cons a x) * star (F (Fin.cons b x))

noncomputable def boxTailTests {n : ℕ} {X : Type*}
    (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ) (a b : X)
    (i : Fin n) (x : Fin n → X) : ℂ :=
  U i.succ (Fin.cons a x) * star (U i.succ (Fin.cons b x))

theorem boxTailTests_misses {n : ℕ} {X : Type*}
    (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : ∀ i, MissesBoxCoordinate (U i) i) (a b : X) (i : Fin n) :
    MissesBoxCoordinate (boxTailTests U a b i) i := by
  intro x c
  simp only [boxTailTests, Fin.cons_update]
  rw [hU i.succ (Fin.cons a x) c, hU i.succ (Fin.cons b x) c]

theorem boxTailTests_norm {n : ℕ} {X : Type*}
    (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (a b : X) (i : Fin n) (x : Fin n → X) :
    ‖boxTailTests U a b i x‖ ≤ 1 := by
  rw [boxTailTests, norm_mul, norm_star]
  exact (mul_le_mul (hU _ _) (hU _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

noncomputable def boxTestCorrelation {n : ℕ} {X : Type*} [Fintype X]
    (F : (Fin n → X) → ℂ) (U : Fin n → (Fin n → X) → ℂ) : ℂ :=
  𝔼 x, F x * ∏ i, U i x

theorem boxTestCorrelation_zero {X : Type*} [Fintype X]
    (F : (Fin 0 → X) → ℂ) (U : Fin 0 → (Fin 0 → X) → ℂ) :
    boxTestCorrelation F U = F (fun i => Fin.elim0 i) := by
  simp only [boxTestCorrelation, Fin.prod_univ_zero, mul_one, expect_empty_tuple]


/-- Average with two independent samples in each coordinate. -/
def boxPhaseMoment {X : Type*} [Fintype X] : (n : ℕ) → ((Fin n → X) → ℂ) → ℂ
  | 0, F => F (fun i => Fin.elim0 i)
  | n+1, F => 𝔼 a, 𝔼 b, boxPhaseMoment n (boxTailPhase F a b)

theorem boxPhaseMoment_zero {X : Type*} [Fintype X] (F : (Fin 0 → X) → ℂ) :
    boxPhaseMoment 0 F = F (fun i => Fin.elim0 i) := by rw [boxPhaseMoment]

theorem boxPhaseMoment_succ {X : Type*} [Fintype X] (n : ℕ)
    (F : (Fin (n + 1) → X) → ℂ) :
    boxPhaseMoment (n + 1) F = 𝔼 a, 𝔼 b, boxPhaseMoment n (boxTailPhase F a b) := by
  rw [boxPhaseMoment]

noncomputable def boxTailAmplitude {n : ℕ} {X : Type*}
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (a : X) (x : Fin n → X) : ℂ :=
  F (Fin.cons a x) * ∏ i : Fin n, U i.succ (Fin.cons a x)

theorem boxTailAmplitude_cross {n : ℕ} {X : Type*}
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (a b : X) (x : Fin n → X) :
    boxTailAmplitude F U a x * star (boxTailAmplitude F U b x) =
      boxTailPhase F a b x * ∏ i, boxTailTests U a b i x := by
  simp only [boxTailAmplitude, boxTailPhase, boxTailTests, star_mul, star_prod,
    Finset.prod_mul_distrib]
  ring

theorem boxTestCorrelation_head {n : ℕ} {X : Type*} [Fintype X]
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : MissesBoxCoordinate (U 0) 0) (base : X) :
    boxTestCorrelation F U =
      𝔼 x : Fin n → X, U 0 (Fin.cons base x) * (𝔼 a, boxTailAmplitude F U a x) := by
  rw [boxTestCorrelation, expect_fin_cons, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro a _
  rw [Fin.prod_univ_succ, missesBoxCoordinate_head hU a base x]
  unfold boxTailAmplitude
  ring

theorem boxTestCorrelation_square_le {n : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ)
    (hU : ∀ x, ‖U 0 x‖ ≤ 1) (hmiss : MissesBoxCoordinate (U 0) 0) :
    ‖boxTestCorrelation F U‖ ^ 2 ≤
      (𝔼 a, 𝔼 b, boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)).re := by
  let base : X := Classical.choice inferInstance
  have h := finite_family_cauchy_schwarz_re
    (fun x : Fin n → X => U 0 (Fin.cons base x)) (boxTailAmplitude F U)
    (fun x => hU (Fin.cons base x))
  rw [← boxTestCorrelation_head F U hmiss base] at h
  simp only [one_pow, one_mul] at h
  simp_rw [boxTailAmplitude_cross] at h
  exact h

theorem boxTest_cauchySchwarz {X : Type*} [Fintype X] [Nonempty X] (n : ℕ) :
    ∀ (F : (Fin (n + 1) → X) → ℂ) (U : Fin (n + 1) → (Fin (n + 1) → X) → ℂ),
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i, MissesBoxCoordinate (U i) i) →
      ‖boxTestCorrelation F U‖ ^ (2 ^ (n + 1)) ≤ (boxPhaseMoment (n + 1) F).re := by
  induction n with
  | zero =>
    intro F U hU hmiss
    simpa only [Nat.zero_add, pow_one, boxPhaseMoment_succ,
      boxPhaseMoment_zero, boxTestCorrelation_zero] using
      boxTestCorrelation_square_le F U (hU 0) (hmiss 0)
  | succ n ih =>
    intro F U hU hmiss
    have hr : (𝔼 a, 𝔼 b, boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)).re ≤
        𝔼 a, 𝔼 b, ‖boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)‖ := by
      simp only [expect_re]
      apply Finset.expect_le_expect
      intro a _
      apply Finset.expect_le_expect
      intro b _
      exact Complex.re_le_norm _
    have hcs := (boxTestCorrelation_square_le F U (hU 0) (hmiss 0)).trans hr
    calc
      _ = (‖boxTestCorrelation F U‖ ^ 2) ^ (2 ^ (n + 1)) := by
        rw [← pow_mul, pow_succ]
        congr 1
        omega
      _ ≤ (𝔼 a, 𝔼 b, ‖boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)‖) ^
          (2 ^ (n + 1)) := pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ ≤ 𝔼 a, 𝔼 b, ‖boxTestCorrelation (boxTailPhase F a b) (boxTailTests U a b)‖ ^
          (2 ^ (n + 1)) := expect_double_pow_two_pow_le (n + 1) _ (fun _ _ => norm_nonneg _)
      _ ≤ 𝔼 a, 𝔼 b, (boxPhaseMoment (n + 1) (boxTailPhase F a b)).re := by
        apply Finset.expect_le_expect
        intro a _
        apply Finset.expect_le_expect
        intro b _
        exact ih _ _ (boxTailTests_norm U hU a b) (boxTailTests_misses U hmiss a b)
      _ = _ := by rw [boxPhaseMoment_succ]; simp only [expect_re]

theorem boxTest_cauchySchwarz_of_pos {X : Type*} [Fintype X] [Nonempty X] {h : ℕ}
    (hh : 0 < h) (F : (Fin h → X) → ℂ) (U : Fin h → (Fin h → X) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hmiss : ∀ i, MissesBoxCoordinate (U i) i) :
    ‖boxTestCorrelation F U‖ ^ (2 ^ h) ≤ (boxPhaseMoment h F).re := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  exact boxTest_cauchySchwarz n F U hU hmiss

end Rectangles

end
end
end Complements
