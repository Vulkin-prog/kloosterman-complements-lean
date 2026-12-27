module

public import KloostermanComplements.BoxDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the two occurrences of a common index -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shifts

open Rectangles Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {K ι κ I J : Type*} [Fintype ι] [Fintype κ] [Fintype I] [Fintype J]

theorem real_four [Nonempty ι] (g : ι → ℂ) :
    (𝔼 i, g i).re^4 ≤ 𝔼 i, ‖g i‖^4 := by
  rw [show 4 = 2*2 by decide,pow_mul,expect_re]
  refine (pow_le_pow_left₀ (sq_nonneg _) (real_mean_sq g) 2).trans ?_
  simpa only [pow_mul] using expect_square_le (fun i => ‖g i‖^2)

theorem real_four_pair [Nonempty ι] [Nonempty κ] (g : ι → κ → ℂ) :
    (𝔼 i, 𝔼 j, g i j).re^4 ≤ 𝔼 i, 𝔼 j, ‖g i j‖^4 := by
  have he := real_four (fun x : ι × κ => g x.1 x.2)
  rw [pairs,pairs (fun x : ι × κ => ‖g x.1 x.2‖^4)] at he
  exact he

theorem interchange {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (F : I → J → ι → κ → E) :
    (𝔼 e : I × ι, 𝔼 f : J × κ, F e.1 f.1 e.2 f.2) =
      𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, F i j a b := by
  simp_rw [pairs (fun e : I × ι => 𝔼 f : J × κ, F e.1 f.1 e.2 f.2),
    pairs (fun f : J × κ => F _ f.1 _ f.2)]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

variable [AddCommGroup K] [Fintype K]

omit [Fintype K] in
theorem minus_law (A : ι → K) (B : κ → K) (F : K → ℝ) :
    (𝔼 u, 𝔼 v, F (step A u-step B v)) = 𝔼 w, F (step (minus A B) w) := by
  rw [← expect_product',univ_product_univ]
  refine Fintype.expect_equiv (Equiv.prodProdProdComm ι ι κ κ) _ _ ?_
  rintro ⟨⟨a,b⟩,c,d⟩
  change F (A b-A a-(B d-B c)) = F (A b-B d-(A a-B c))
  congr 1
  abel

theorem mixed_identity (X : I → ι → K) (A : I → κ → K) (V : K → ℂ) :
    (𝔼 e : I × κ × κ, 𝔼 f : I × κ × κ,
      two (X e.1) (X f.1) (diff V (step (A e.1) e.2 - step (A f.1) f.2))) =
    𝔼 i, 𝔼 j, three (X i) (X j) (minus (A i) (A j)) V := by
  rw [interchange (fun i j u v => two (X i) (X j) (diff V (step (A i) u - step (A j) v)))]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    minus_law _ _ (fun h => two (X i) (X j) (diff V h))

theorem separate [Nonempty I] [Nonempty ι] [Nonempty κ]
    (X : I → ι → K) (A : I → κ → K) {V : K → ℂ} (hv : UnitBound V) :
    (𝔼 n, two (X n) (A n) V)^8 ≤ 𝔼 i, 𝔼 j, three (X i) (X j) (minus (A i) (A j)) V := by
  let W (e : I × κ × κ) := dual (X e.1) (step (A e.1) e.2) V
  let G (e f : I × κ × κ) := mixed (X e.1) (X f.1) V (step (A e.1) e.2) (step (A f.1) f.2)
  have he : (𝔼 n, two (X n) (A n) V)^2 ≤ (𝔼 e, 𝔼 f, G e f).re := by
    rw [two_dual]
    have hi := finite_family_cauchy_schwarz_re V W hv
    rw [one_pow,one_mul] at hi
    exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans hi
  rw [show 8 = 2*4 by decide,pow_mul,← mixed_identity]
  exact (pow_le_pow_left₀ (sq_nonneg _) he 4).trans ((real_four_pair G).trans
    (expect_le_expect fun _ _ => expect_le_expect fun _ _ => mixed_four _ _ hv _ _))

end Shifts

end
end
end Complements
