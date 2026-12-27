module

public import KloostermanComplements.TransformNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using the hybrid sieve on both rescaled sequences -/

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
open Plane MeasureTheory
variable {q d l r i j g k w z : ℕ} {f : Frequency} {s : Band}
  {W Ψ : ℝ → ℂ} {t u v : ℝ}

open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height
variable {L D : ℝ} {J : ℕ} {I : Finset ℕ}
variable {c e : ℕ → ℂ}

structure SequenceBound (U : ℝ) (a : ℤ → ℂ) (R : ℕ) (T B : ℝ) : Prop where
  positive : 0 < U
  long : (R:ℝ)^3*T ≤ U
  bounded : ∀ i ∈ dyad U, ‖a i‖ ≤ B

theorem SequenceBound.scaled (ha : SequenceBound U a R T B) (hd : 0 < d)
    (hi : i ∈ slab (U/d)) : ‖Model.scaled a d i‖ ≤ B :=
  ha.bounded _ ((nat_dyad ha.positive.le).mpr ((scale_slab ha.positive.le hd).mpr hi))

theorem SequenceBound.depleted (ha : SequenceBound U a R T B) (hb : 0 ≤ B)
    (hd : 0 < d) (g : ℕ) (hi : i ∈ slab (U/d)) : ‖Model.depleted a d g i‖ ≤ B := by
  unfold Model.depleted
  split_ifs
  · exact ha.scaled hd hi
  rwa [norm_zero]

theorem SequenceBound.length (ha : SequenceBound U a R T B) (ht : 1 ≤ T)
    (hd : d ∈ Icc 1 R) : (R:ℝ)^2*T ≤ U/d := by
  obtain ⟨hd,hR⟩ := mem_Icc.mp hd
  have ht' := zero_lt_one.trans_le ht
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hR) (by positivity)).trans ?_
  linarith only [ha.long]

theorem two_sides (ha : SequenceBound U a R T B) (hb : SequenceBound V b R T B)
    (hB : 0 ≤ B) (ht : 1 ≤ T) (hd : d ∈ Icc 1 R) (hg : g ∈ Icc 1 R) :
    (∑ f ∈ pool R, amount T (fun t => side U d (depleted a d g) f t *
      side V g (scaled b g) f t)) ≤ 8*hybridConstant*B^2 := by
  have hd' : 0 < d := (mem_Icc.mp hd).1
  have hg' : 0 < g := (mem_Icc.mp hg).1
  have hr : 0 < R := hd'.trans_le (mem_Icc.mp hd).2
  have hu := div_pos ha.positive (show (0:ℝ) < d by positivity)
  have hv := div_pos hb.positive (show (0:ℝ) < g by positivity)
  refine (sum_le_sum (s := pool R) fun f _ => side_mean U V T d g
    (depleted a d g) (scaled b g) f).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (normalized_hybrid hu hr ht (ha.length ht hd) hB
    (fun _ hi => ha.depleted hB hd' g hi)) (normalized_hybrid hv hr ht (hb.length ht hg)
      hB (fun _ hi => hb.scaled hg' hi))).trans_eq ?_
  ring

theorem two_sides_weighted (ha : SequenceBound U a R T B) (hb : SequenceBound V b R T B)
    (hB : 0 ≤ B) (ht : 1 ≤ T) (hd : d ∈ Icc 1 R) (hg : g ∈ Icc 1 R) (w : ℕ) :
    (∑ f ∈ pool R, amount T (fun t => scalarPhase w t *
      (side U d (depleted a d g) f t * side V g (scaled b g) f t))) ≤
        1/(w:ℝ)*(8*hybridConstant*B^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (two_sides ha hb hB ht hd hg) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun f _ => amount_product (scalar_continuous w)
    ((side_continuous _ _ _ _).mul (side_continuous _ _ _ _))
      (fun t => (scalar_norm w t).le) T

theorem in_divisor_range (hw : w ∈ Icc 1 R) (hd : d ∈ w.divisors) : d ∈ Icc 1 R :=
  mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd (mem_Icc.mp hw).1
    (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hw).2⟩

theorem restricted_total (ha : SequenceBound U a R T B) (hb : SequenceBound V b R T B)
    (hB : 0 ≤ B) (ht : 1 ≤ T) (hw : w ∈ Icc 1 R) :
    (∑ f ∈ pool R, amount T (restricted (input U V a b) w f)) ≤
      w.divisors.card * (1/(w:ℝ)*(8*hybridConstant*B^2)) := by
  let G (d : ℕ) (f : Frequency) (t : ℝ) :=
    scalarPhase w t * (side U d (depleted a d (w/d)) f t *
      side V (w/d) (scaled b (w/d)) f t)
  have hc (d : ℕ) (f : Frequency) : Continuous (G d f) :=
    (scalar_continuous _).mul ((side_continuous ..).mul (side_continuous ..))
  calc
    _ ≤ ∑ f ∈ pool R, ∑ d ∈ w.divisors, amount T (G d f) := by
      refine sum_le_sum fun f _ => ?_
      rw [show restricted (input U V a b) w f = (fun t => ∑ d ∈ w.divisors, G d f t) from
        funext (factor_restricted ha.positive.le hb.positive.le (mem_Icc.mp hw).1 a b f)]
      exact amount_sum T _ _ fun d _ => hc d f
    _ ≤ ∑ _ ∈ w.divisors, 1/(w:ℝ)*(8*hybridConstant*B^2) := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => two_sides_weighted ha hb hB ht (in_divisor_range hw hd)
        (in_divisor_range hw (Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),(Nat.mem_divisors.mp hd).2⟩)) w
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Model

end
end
end Complements
