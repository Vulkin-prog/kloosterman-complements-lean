module

public import KloostermanComplements.MellinParameters
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sampling a fixed smooth cutoff and moving a constant into the coefficients -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mellin

open Plane Sampling.Cubes Shifts LocalCube
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {x y t a b u v A K q δ : ℝ} {F V : ZMod p → ℂ}

open Peaks Insertion Sampling.Arc

variable {l d n m R : ℕ} [NeZero l] [NeZero d] [NeZero m]
    {χ : DirichletCharacter ℂ d} {Z T D M B U : ℝ} {G : ZMod p → ℂ}

variable {Q : ℝ}

variable {P : ℕ → ℝ → Prop} {W : ℕ → ZMod p → ℂ}

open Filter

variable {X S ε θ : ℝ}

structure Cutoff (Ψ : ℝ → ℂ) (B : ℝ) : Prop where
  positive : 1 ≤ B
  support : ∀ x, Ψ x ≠ 0 → x ∈ Set.Icc (1/2:ℝ) 5
  bounded : ∀ x, ‖Ψ x‖ ≤ B
  lip : ∀ x y, ‖Ψ x - Ψ y‖ ≤ B* |x-y|

variable {Ψ : ℝ → ℂ}

theorem cutoff_exists (hc : HasCompactSupport Ψ) (hd : ContDiff ℝ 1 Ψ)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Set.Icc (1/2:ℝ) 5) : ∃ B, Cutoff Ψ B := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  obtain ⟨C,hb⟩ := hc.exists_bound_of_continuous hd.continuous
  refine ⟨max 1 (max C (L:ℝ)),le_max_left _ _,hs,fun x =>
    (hb x).trans ((le_max_left C _).trans (le_max_right _ _)),?_⟩
  intro x y
  have he := hl.dist_le_mul x y
  rw [dist_eq_norm,Real.dist_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

def sampled (p : ℕ) [NeZero p] (Ψ : ℝ → ℂ) (B X : ℝ) (z : ZMod p) :=
  Ψ (z.val/X) / B

theorem Cutoff.unit (h : Cutoff Ψ B) (X : ℝ) (p : ℕ) [NeZero p] :
    UnitBound (sampled p Ψ B X) := by
  have hp := zero_lt_one.trans_le h.positive
  intro z
  rw [sampled,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
  exact (div_le_one hp).mpr (h.bounded _)

omit [NeZero p] in
theorem Cutoff.atEnd (h : Cutoff Ψ B) (hx : 0 < X) (hl : 4000*X ≤ p) :
    Ψ ((p:ℝ)/X) = Ψ 0 := by
  have he : Ψ 0 = 0 := by
    by_contra hn
    linarith [(h.support _ hn).1]
  rw [he]
  by_contra hn
  linarith [(div_le_iff₀ hx).mp (h.support _ hn).2]

theorem Cutoff.value (h : Cutoff Ψ B) (hx : 0 < X) (hl : 4000*X ≤ p)
    {i : ℕ} (hi : i ≤ p) : sampled p Ψ B X i = Ψ (i/X)/B := by
  rw [sampled]
  rcases hi.eq_or_lt with rfl|hh
  · rw [ZMod.natCast_self,ZMod.val_zero,Nat.cast_zero,zero_div,h.atEnd hx hl]
  rw [ZMod.val_cast_of_lt hh]

theorem Cutoff.variation (h : Cutoff Ψ B) (hx : 0 < X) (hl : 4000*X ≤ p)
    (hu : (p:ℝ) ≤ 8000*X) : jump (sampled p Ψ B X) ≤ 8000 := by
  have hp := zero_lt_one.trans_le h.positive
  rw [← jump_range,partialJump]
  refine le_trans (sum_le_sum (g := fun _ => 1/X) ?_) ?_
  · intro i hi
    have hi' := mem_range.mp hi
    rw [h.value hx hl hi',h.value hx hl hi'.le,Nat.cast_succ,← sub_div,
      norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
    refine (div_le_div_of_nonneg_right (h.lip _ _) hp.le).trans_eq ?_
    rw [← sub_div,add_sub_cancel_left,abs_of_pos (by positivity)]
    field_simp
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_iff₀ hx).mpr hu

theorem Cutoff.window (h : Cutoff Ψ B) (hx : 0 < X) (hl : 4000*X ≤ p)
    (hu : (p:ℝ) ≤ 8000*X) :
    Interior 16000 8000 (sampled p Ψ B X) ∧ Front (sampled p Ψ B X) := by
  have hs (z : ZMod p) (hz : sampled p Ψ B X z ≠ 0) :
      p / (16000:ℝ) ≤ z.val ∧ 8*z.val < p := by
    have hn : Ψ (z.val/X) ≠ 0 := fun hh => hz (by rw [sampled,hh,zero_div])
    obtain ⟨ha,hb⟩ := h.support _ hn
    have ha' := (le_div_iff₀ hx).mp ha
    have hb' := (div_le_iff₀ hx).mp hb
    exact ⟨by linarith, by exact_mod_cast (show 8*(z.val:ℝ) < p by linarith)⟩
  refine ⟨⟨⟨h.unit _ _,?_,h.variation hx hl hu⟩,by norm_num,fun _ hz => (hs _ hz).1⟩,
    fun _ hz => (hs _ hz).2⟩
  intro z hz
  have := (hs z hz).2
  omega

end Mellin

end
end
end Complements
