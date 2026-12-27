module

public import KloostermanComplements.FromMellin
public import FreeNumerator.InflatedGauss
public import PrimeVariance.Conductors
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import FreeNumerator.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Gauss sum at a general frequency and its exact divisibility condition -/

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

def shiftedGauss (ψ : DC d) (q z : ℕ) : ℂ :=
  ∑ h ∈ range q, ch q ((z*h:ℕ):ZMod q) * ψ h

theorem primitive_gauss [NeZero d] {ψ : DC d} (hψ : ψ.IsPrimitive) (z : ℕ) :
    shiftedGauss ψ d z = ψ⁻¹ z * gaussSum ψ stdAddChar := by
  rw [← gaussSum_mulShift_of_isPrimitive stdAddChar hψ (z:ZMod d),
    shiftedGauss, ← FreeNumerator.sum_val, gaussSum]
  simp_rw [Nat.cast_mul,natCast_zmod_val,ch_std,AddChar.mulShift_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem gauss_zero (hd : 0 < d) (hl : 0 < l) (hn : ¬ l ∣ z) (ψ : DC d) :
    shiftedGauss ψ (l*d) z = 0 := by
  let q := l*d
  let : NeZero q := ⟨(Nat.mul_pos hl hd).ne'⟩
  let projectMod := castHom (show d ∣ q from dvd_mul_left ..) (ZMod d)
  let H (x : ZMod q) := ch q (z*x) * ψ (projectMod x)
  have he : shiftedGauss ψ q z = ∑ x : ZMod q, H x := by
    rw [shiftedGauss,← FreeNumerator.sum_val]
    refine sum_congr rfl fun x _ => ?_
    unfold H
    rw [← map_natCast projectMod x.val,Nat.cast_mul,natCast_zmod_val]
  have hu : ch q ((z:ZMod q)*d) ≠ 1 := by
    rw [← Nat.cast_mul,ch_std,Ne,char_zero_iff,natCast_eq_zero_iff]
    exact fun h => hn (Nat.dvd_of_mul_dvd_mul_right hd h)
  rw [he]
  have hx : ∑ x : ZMod q, H x = ch q ((z:ZMod q)*d) * ∑ x : ZMod q, H x := by
    rw [mul_sum,← Equiv.sum_comp (Equiv.addLeft (d:ZMod q)) H]
    exact sum_congr rfl fun x _ => by
      change H (d+x) = _
      simp only [H,mul_add,ch_add,map_add,map_natCast,natCast_self,zero_add,mul_assoc]
  exact (mul_eq_zero.mp (show (ch q ((z:ZMod q)*d)-1)*∑ x : ZMod q, H x = 0 by
    rw [sub_mul,one_mul,← hx,sub_self])).resolve_left (sub_ne_zero.mpr hu)

theorem reduce_phase (hl : 0 < l) (hd : 0 < d) (i : ℕ) :
    ch (l*d) ((l*i:ℕ):ZMod (l*d)) = ch d i := by
  rw [Nat.cast_mul,reduce_ch hl hd,map_natCast]

theorem gauss_repeat (hd : 0 < d) (hl : 0 < l) (k : ℕ) (ψ : DC d) :
    shiftedGauss ψ (l*d) (l*k) = l * shiftedGauss ψ d k := by
  let : NeZero d := ⟨hd.ne'⟩
  have hh := FreeNumerator.Weights.many_runs 0 l (fun x : ZMod d => ch d (k*x) * ψ x)
  simp only [zero_add] at hh
  rw [shiftedGauss,shiftedGauss,← FreeNumerator.sum_val d]
  simp_rw [Nat.mul_assoc,reduce_phase hl hd,Nat.cast_mul,natCast_zmod_val]
  exact hh

end Model

end
end
end Complements
