module

public import KloostermanComplements.SparseGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact expansion through primitive characters, also for imprimitive levels -/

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
open PrimeVariance FreeNumerator FreeNumerator.Conduct FreeNumerator.Tree
open DirichletCharacter ZMod
variable {q d l r i j g k w z : ℕ}

def amplitude (r l : ℕ) (ψ : DC d) : ℂ :=
  (l:ℂ) * (ArithmeticFunction.moebius (r/l):ℂ) * ψ⁻¹ (r/l:ℕ)

def divisorTrace (r : ℕ) (ψ : DC d) (z : ℕ) : ℂ :=
  ∑ l ∈ r.divisors, if l ∣ z then amplitude r l ψ * ψ (z/l:ℕ) else 0

theorem shrink_phase (hq : 0 < q) (hg : g ∣ q) (w : ℕ) :
    ch q ((g*w:ℕ):ZMod q) = ch (q/g) w := by
  have hp := Nat.pos_of_dvd_of_pos hg hq
  have he := reduce_phase hp (Nat.div_pos (Nat.le_of_dvd hq hg) hp) w
  exact (congrArg (fun s => ch s ((g*w:ℕ):ZMod s)) (Nat.mul_div_cancel' hg).symm).trans he

theorem shrink_shifted (hq : 0 < q) (hg : g ∣ q) (ψ : DC d) (z : ℕ) :
    ∑ i ∈ range q with g ∣ i, ch q ((z*i:ℕ):ZMod q) * ψ i =
      ψ g * shiftedGauss ψ (q/g) z := by
  rw [sum_multiples_range hq hg,shiftedGauss,mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [Nat.mul_left_comm z g i,shrink_phase hq hg,Nat.cast_mul g i,map_mul]
    ring

theorem gauss_dilate [NeZero d] {ψ : DC d} (hψ : ψ.IsPrimitive) (hl : 0 < l)
    (z : ℕ) : shiftedGauss ψ⁻¹ (l*d) z =
    if l ∣ z then l * (ψ (z/l:ℕ) * gaussSum ψ⁻¹ stdAddChar) else 0 := by
  split_ifs with h
  · conv_lhs => rw [← Nat.mul_div_cancel' h]
    rw [gauss_repeat (NeZero.pos d) hl,primitive_gauss hψ.inv,inv_inv]
  exact gauss_zero (NeZero.pos d) hl h _

theorem induced_gauss [NeZero d] (hq : 0 < q) (hd : d ∣ q)
    {ψ : DC d} (hψ : ψ.IsPrimitive) (z : ℕ) :
    shiftedGauss (changeLevel hd ψ)⁻¹ q z =
      gaussSum ψ⁻¹ stdAddChar * divisorTrace (q/d) ψ z := by
  have hs := Nat.div_pos (Nat.le_of_dvd hq hd) (NeZero.pos d)
  rw [← map_inv]
  change twistI (fun i => ch q ((z*i:ℕ):ZMod q)) (range q) (changeLevel hd ψ⁻¹) = _
  rw [lift_part,sieve_identity hs,divisorTrace,← Nat.sum_div_divisors (q/d)
    (fun l => if l ∣ z then amplitude (q/d) l ψ * ψ (z/l:ℕ) else 0), mul_sum]
  refine sum_congr rfl fun g hg => ?_
  have hdg := Nat.dvd_of_mem_divisors hg
  have hqg := hdg.trans (Nat.div_dvd_of_dvd hd)
  have he : q/g = (q/d/g)*d := by
    rw [Nat.mul_comm,← Nat.mul_div_assoc d hdg,Nat.mul_div_cancel' hd]
  rw [shrink_shifted hq hqg,he,gauss_dilate hψ
    (Nat.div_pos (Nat.le_of_dvd hs hdg) (Nat.pos_of_mem_divisors hg))]
  split_ifs
  · rw [amplitude,Nat.div_div_self hdg hs.ne']
    ring
  simp

end Model

end
end
end Complements
