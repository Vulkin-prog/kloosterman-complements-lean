module

public import KloostermanComplements.InducedTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ramanujan sums resolved by exact conductor -/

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

def ramanujan (q z w : ℕ) : ℂ :=
  ∑ i ∈ FreeNumerator.units q,
    ch q ((z*i:ℕ):ZMod q) * conj (ch q ((w*i:ℕ):ZMod q))

theorem shifted_units [NeZero q] (ψ : DC q) (z : ℕ) :
    shiftedGauss ψ q z = ∑ i : (ZMod q)ˣ, ch q (z*i.val) * ψ i.val := by
  rw [shiftedGauss,← sum_subset (show FreeNumerator.units q ⊆ range q from
    filter_subset ..)]
  · rw [← FreeNumerator.sum_val_units]
    simp_rw [Nat.cast_mul,natCast_zmod_val]
  · intro i hi hu
    have hc : ¬ i.Coprime q := fun h => hu (mem_filter.mpr ⟨hi,h⟩)
    rw [ψ.map_nonunit (mt (isUnit_iff_coprime i q).mp hc),mul_zero]

theorem gram_product [NeZero q] (a b : (ZMod q)ˣ → ℂ) :
    ∑ χ : DC q, (∑ i, a i * χ i.val) * conj (∑ i, b i * χ i.val) =
      (q.totient:ℂ) * ∑ i, a i * conj (b i) := by
  calc
    _ = ∑ i, ∑ j, (a i * conj (b j)) * PrimeVariance.gram univ j.val i.val := by
      simp only [PrimeVariance.gram,map_sum,map_mul,mul_sum,sum_mul]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun χ _ => by ring
    _ = _ := by
      simp only [gram_all,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,← sum_mul]
      exact mul_comm ..

theorem ramanujan_orthogonal [NeZero q] (z w : ℕ) :
    ∑ χ : DC q, shiftedGauss χ⁻¹ q z * conj (shiftedGauss χ⁻¹ q w) =
      (q.totient:ℂ) * ramanujan q z w := by
  refine (Equiv.sum_comp (Equiv.inv (DC q))
    (fun χ => shiftedGauss χ q z * conj (shiftedGauss χ q w))).trans ?_
  simp_rw [shifted_units]
  rw [gram_product,ramanujan,← FreeNumerator.sum_val_units]
  simp_rw [Nat.cast_mul,natCast_zmod_val]

def projection (q d : ℕ) (ψ : DC d) (z w : ℕ) : ℂ :=
  ((d:ℂ)/q.totient) * divisorTrace (q/d) ψ z * conj (divisorTrace (q/d) ψ w)

theorem ramanujan_conductor [NeZero q] (z w : ℕ) :
    ramanujan q z w = ∑ d ∈ q.divisors, ∑ ψ ∈ PrimeVariance.primitive d,
      projection q d ψ z w := by
  have ht : (q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ ht
  rw [← ramanujan_orthogonal,mul_sum]
  simp_rw [mul_sum]
  refine sum_conductors _ (fun d ψ => (q.totient:ℂ) * projection q d ψ z w) ?_
  intro d hd ψ hψ
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  have hp : ψ.IsPrimitive := (mem_primitive _).mp hψ
  have he : gaussSum ψ⁻¹ stdAddChar * conj (gaussSum ψ⁻¹ stdAddChar) = (d:ℂ) := by
    rw [Complex.mul_conj',norm_gaussSum_stdAddChar hp.inv,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast]
  rw [induced_gauss (NeZero.pos q) hd hp,induced_gauss (NeZero.pos q) hd hp,map_mul,
    mul_mul_mul_comm,he,projection]
  field_simp

end Model

end
end
end Complements
