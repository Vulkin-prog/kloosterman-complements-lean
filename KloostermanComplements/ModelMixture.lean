module

public import KloostermanComplements.WindowPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One bound for every mixture at a fixed divisor -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion Sampling.Cubes Shifts
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

variable {q r l d : ℕ} [NeZero q] [NeZero r] [NeZero l] [NeZero d]
  {V : ZMod q → ℂ} {W : ZMod r → ℂ} {F G : ZMod p → ℂ}
  {R S : ℝ} {a₁ a₂ : ℤ}

def test (a F : ZMod p → ℂ) := 𝔼 x, F x * a x

def Mixture (E : Set (ZMod p → ℂ)) (M : ℝ) (F : ZMod p → ℂ) :=
  ∀ (a : ZMod p → ℂ) (B : ℝ), 0 ≤ B →
    (∀ f ∈ E, ‖test a f‖ ≤ B) → ‖test a F‖ ≤ M*B

variable {E D : Set (ZMod p → ℂ)} {M N B : ℝ}

theorem mixture_mul {f : ZMod p → ℂ} (hf : f ∈ E) (w : ℂ) :
    Mixture E ‖w‖ (fun x => w*f x) := by
  intro a B _ h
  simp only [test,mul_assoc,← mul_expect,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ hf) (norm_nonneg _)

theorem mixture_sum {ι : Type*} (s : Finset ι) (V : ι → ZMod p → ℂ) (m : ι → ℝ)
    (hv : ∀ i ∈ s, Mixture E (m i) (V i)) (hm : ∑ i ∈ s, m i ≤ M) :
    Mixture E M (fun x => ∑ i ∈ s, V i x) := by
  intro a B hb h
  simp only [test,sum_mul,expect_sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => hv i hi a B hb h).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hm hb

theorem test_left (F G : ZMod p → ℂ) (z ξ : ZMod p) :
    ft (cross F G z) ξ =
      test (fun y => star (G (y-z))*star (wave ξ (y-z))) F := by
  refine Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,cross,mul_assoc]

theorem test_right (F G : ZMod p → ℂ) (z ξ : ZMod p) :
    ‖ft (cross F G z) ξ‖ =
      ‖test (fun x => star (F (x+z))*wave ξ x) G‖ := by
  rw [← norm_star,ft,← expect_star,test]
  refine congrArg (fun w : ℂ => ‖w‖) (expect_congr rfl fun x _ => ?_)
  simp only [cross,star_mul,star_star]
  ring

theorem mixture_pair (hf : Mixture E M F) (hg : Mixture D N G)
    (hn : 0 ≤ N) (hb : 0 ≤ B) (z ξ : ZMod p)
    (h : ∀ f ∈ E, ∀ g ∈ D, ‖ft (cross f g z) ξ‖ ≤ B) :
    ‖ft (cross F G z) ξ‖ ≤ M * (N * B) := by
  rw [test_left]
  refine hf _ _ (mul_nonneg hn hb) fun f he => ?_
  rw [← test_left,test_right]
  refine hg _ _ hb fun g hd => ?_
  rw [← test_right]
  exact h _ he _ hd

theorem mixture_point (hf : Mixture E M F) (hb : 0 ≤ B)
    (h : ∀ f ∈ E, ∀ x, ‖f x‖ ≤ B) (x : ZMod p) : ‖F x‖ ≤ M*B := by
  let a (y : ZMod p) := if y = x then (p:ℂ) else 0
  have he (f : ZMod p → ℂ) : test a f = f x := by
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    rw [test,Fintype.expect_eq_sum_div_card,ZMod.card]
    simp [a,mul_ite,hp]
  rw [← he F]
  exact hf a B hb fun f hv => by rw [he];exact h f hv x

end Peaks

end
end
end Complements
