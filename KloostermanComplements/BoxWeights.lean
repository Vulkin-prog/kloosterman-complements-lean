module

public import KloostermanComplements.BoxLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Repeated divisor weights on rectangular products -/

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

def scaled (a : ℤ) (q d : ℕ) (I J K : Finset ℕ) (f g h : ℕ → ℂ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f i * g j * h k * weight a q (d*(i*j*k))

def Bound (a : ℤ) (q N : ℕ) (f g h : ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ d l U r V s W : ℕ, U*V*W ≤ N →
    ‖scaled a q d (Ioc l U) (Ioc r V) (Ioc s W) f g h‖ ≤ B

lemma Bound.rotate (hb : Bound a q N f g h B) : Bound a q N g h f B := by
  intro d l U r V s W hprod
  refine le_trans (le_of_eq ?_) (hb d s W l U r V (by rw [show W*U*V=U*V*W by ring]; exact hprod))
  apply congrArg (fun z : ℂ => ‖z‖)
  unfold scaled
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [show i*j*k = j*k*i by ring]
  ring

lemma scaled_head :
    scaled a q d I J K f g h =
      ∑ i ∈ I, f i * ∑ j ∈ J, ∑ k ∈ K, g j * h k * weight a q (d*(i*j*k)) := by
  simp only [scaled,mul_sum, mul_assoc]

lemma scaled_lift :
    scaled a q d (Ioc l U) J K (lift Y α f) g h =
    ∑ t ∈ Icc 1 Y, α t * scaled a q (d*t) (Ioc (l/t) (U/t)) J K f g h := by
  rw [scaled_head,lift_expand]
  refine sum_congr rfl fun t _ => ?_
  rw [scaled_head]
  simp only [mul_assoc]

lemma Bound.lift_first (hb : Bound a q N f g h B) (hα : ∀ i, ‖α i‖ ≤ 1) (Y : ℕ) :
    Bound a q N (lift Y α f) g h (Y*B) := by
  intro d l U r V s W hprod
  rw [scaled_lift]
  calc
    _ ≤ ∑ _ ∈ Icc 1 Y, B := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun t _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hα t)).trans ?_
      exact hb _ _ _ _ _ _ _ ((Nat.mul_le_mul_right W
        (Nat.mul_le_mul_right V (Nat.div_le_self U t))).trans hprod)
    _ = _ := by simp [Nat.card_Icc]

def model (Y : ℕ) (α β : ℕ → ℂ) : ℕ → ℂ := lift Y α (lift Y β 1)

lemma Bound.model_first (hb : Bound a q N 1 g h B) (hα : ∀ i, ‖α i‖ ≤ 1)
    (hβ : ∀ i, ‖β i‖ ≤ 1) (Y : ℕ) :
    Bound a q N (model Y α β) g h (Y*(Y*B)) :=
  (hb.lift_first hβ Y).lift_first hα Y

lemma Bound.six (hb : Bound a q N 1 1 1 B) (hα : ∀ i, ‖α i‖ ≤ 1)
    (hβ : ∀ i, ‖β i‖ ≤ 1) (Y : ℕ) :
    Bound a q N (model Y α β) (model Y α β) (model Y α β) ((Y:ℝ)^6*B) := by
  have h₁ := hb.model_first hα hβ Y
  have h₂ := h₁.rotate.model_first hα hβ Y
  have h₃ := h₂.rotate.model_first hα hβ Y
  convert h₃ using 1
  ring

lemma Bound.volume (hb : Bound a q N f g h B) (hprod : U*V*W ≤ N) (l r s : ℕ) :
    ‖vol a q (Ioc l U) (Ioc r V) (Ioc s W) f g h‖ ≤ B := by
  simpa only [vol,scaled,one_mul] using hb 1 l U r V s W hprod

lemma Comparison.six (hc : Comparison C) (hC : 0 ≤ C) (hN : 2 ≤ N)
    (hq : 0 < q) (ha : q.Coprime a.natAbs) (hQ : (q:ℝ) ≤ (N:ℝ)^(101/200:ℝ))
    (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ i, ‖β i‖ ≤ 1) (Y : ℕ) :
    Bound a q N (model Y α β) (model Y α β) (model Y α β)
      ((Y:ℝ)^6*(C*(N:ℝ)^(493/1000:ℝ))) := by
  refine Bound.six ?_ hα hβ Y
  intro d l U r V s W hprod
  simpa only [scaled,disc,Pi.one_apply,one_mul] using hc.bound hC hN hq ha hQ hprod d l r s

end RoughBox

end
end
end Complements
