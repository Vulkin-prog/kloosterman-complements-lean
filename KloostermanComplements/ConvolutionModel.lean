module

public import KloostermanComplements.ConvolutionSize
public import BilinearSampling.ArcSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A subpower bound and an explicit uniformity transfer from a Fourier approximation -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Model

open Sampling.Cubes Spectrum Products Insertion Amplification Mellin Filter
open scoped BigOperators ComplexConjugate

variable {p R : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*}

theorem difference_le (hm : 0 < M) (hn : 0 < N) (hp : 4*(M*N) < p)
    {e : Expansion p R A K Q T ι} (h : Budget p R A K Q T)
    (h₁ : ∀ i ∈ dyad M, ‖a i‖ ≤ Q) (h₂ : ∀ j ∈ dyad N, ‖b j‖ ≤ Q)
    (x : ZMod p) : ‖(convolution p M N a b-e.full) x‖ ≤ 2*Q^3 := by
  have hq := zero_lt_one.trans_le h.norm
  have he : (x.val.divisors.card:ℝ) ≤ Q := by
    by_cases hz : x.val = 0
    · simpa only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero] using hq.le
    exact h.divisors _ (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz,x.val_lt.le⟩)
  have hc := (convolution_le hm hn hp hq.le h₁ h₂ x).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg Q))
  rw [Pi.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  linarith [e.full_bound h x,pow_le_pow_right₀ h.norm (by decide : (2:ℕ) ≤ 3)]

theorem cyclic_cut (z : ZMod p) {l : ℕ} (hl : l ≤ p)
    (h : gowersNorm 3 F ≤ B) :
    gowersNorm 3 (fun x => Sampling.Arc.count z l x * F x) ≤ Sampling.Arc.fee p * B := by
  have hp := Real.log_nonneg (by exact_mod_cast (NeZero.pos p : 1 ≤ p) : (1:ℝ) ≤ p)
  exact (Sampling.Arc.cut_norm 1 z hl F).trans
    (mul_le_mul_of_nonneg_left h (by unfold Sampling.Arc.fee;linarith))

def index (X : ℝ) := ⌊X^(1/600:ℝ)⌋₊

def height (X : ℝ) := X^(1/300:ℝ)

def cut (X : ℝ) := X^(1/10000:ℝ)

theorem cut_range (hx : 1 ≤ X) : 1 ≤ cut X ∧ cut X ≤ height X :=
  ⟨Real.one_le_rpow hx (by norm_num),Real.rpow_le_rpow_of_exponent_le hx (by norm_num)⟩

theorem low_power (hx : 1 ≤ X) (ε : ℝ) :
    X^ε * (cut X)^3 ≤ X^(6*(1/10000:ℝ)+ε) := by
  have hp := zero_lt_one.trans_le hx
  rw [cut,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)

theorem high_power (hx : 1 ≤ X) (ε : ℝ) :
    X^ε * (cut X)^(-(1/128):ℝ) ≤ X^(ε-1/(10000*75264)) := by
  have hp := zero_lt_one.trans_le hx
  rw [cut,← Real.rpow_mul hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end Model

end
end
end Complements
