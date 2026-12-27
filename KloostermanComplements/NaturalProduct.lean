module

public import KloostermanComplements.ReadDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identify the product series on positive integers before taking residues -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
open FreeNumerator (Segment Logs phase)
variable {P : ℕ} {f₀ : ZMod P → ℂ}
open Insertion (convolution)

def liftSeq (u : ℕ → ℂ) (i : ℤ) := u i.toNat

def productSeq (U V : ℝ) (u v : ℕ → ℂ) (m : ℕ) :=
  ∑ i ∈ box U, ∑ j ∈ box V, if i*j = m then u i*v j else 0

def productSeries (U V : ℝ) (u v : ℕ → ℂ) := Model.input U V (liftSeq u) (liftSeq v)

theorem liftSeq_bound (hu : 0 ≤ U) (hf : ∀ i ∈ box U, ‖u i‖ ≤ A) :
    ∀ i ∈ dyad U, ‖liftSeq u i‖ ≤ A := by
  intro i hi
  refine hf _ ?_
  change i.toNat ∈ Model.slab U
  rw [← Model.nat_dyad hu,Int.toNat_of_nonneg (Model.dyad_positive hu hi).le]
  exact hi

theorem product_range (hu : 0 < U) (hv : 0 < V) (hi : i ∈ box U) (hj : j ∈ box V) :
    i*j ∈ sourceBand (U*V) := by
  obtain ⟨hl,hr⟩ := (inside hu.le).mp hi
  obtain ⟨hl',hr'⟩ := (inside hv.le).mp hj
  rw [mem_sourceBand (by positivity),Nat.cast_mul]
  exact ⟨(mul_lt_mul_of_pos_right hl hv).trans
    (mul_lt_mul_of_pos_left hl' (hu.trans hl)),
    (mul_le_mul hr hr' (by positivity) (by positivity)).trans_eq (by ring)⟩

theorem product_apply (hu : 0 < U) (hv : 0 < V) (u v F : ℕ → ℂ) :
    ∑ m ∈ sourceBand (U*V), productSeq U V u v m * F m =
      ∑ i ∈ box U, ∑ j ∈ box V, u i * v j * F (i*j) := by
  simp only [productSeq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj => by simp [ite_mul,product_range hu hv hi hj]

theorem product_cycle (hu : 0 < U) (hv : 0 < V) (hp : 4*(U*V) < P)
    (u v : ℕ → ℂ) (hm : m ∈ sourceBand (U*V)) :
    productSeq U V u v m = convolution P U V (liftSeq u) (liftSeq v) m := by
  have hh (i : ℕ) (hi : i ∈ sourceBand (U*V)) : i < P := by
    exact_mod_cast ((mem_sourceBand (by positivity)).mp hi).2.trans_lt hp
  rw [productSeq,convolution,Model.dyad_sum_nat hu.le]
  refine sum_congr rfl fun i hi => ?_
  rw [Model.dyad_sum_nat hv.le]
  refine sum_congr rfl fun j hj => ?_
  have he : ((i*j:ℕ):ZMod P) = m ↔ i*j = m := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    simpa only [ZMod.val_cast_of_lt (hh _ (product_range hu hv hi hj)),
      ZMod.val_cast_of_lt (hh _ hm)] using congrArg ZMod.val h
  simp only [Int.cast_natCast,← Nat.cast_mul,he,liftSeq,Int.toNat_natCast]

theorem bands_disjoint (M : ℝ) : Disjoint (box M) (box (2*M)) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact (not_lt.mpr (mem_Ioc.mp hi).2) (mem_Ioc.mp hj).1

theorem bands_eq (M : ℝ) : sourceBand M = box M ∪ box (2*M) := by
  ext i
  have he : ⌊2*(2*M)⌋₊ = ⌊4*M⌋₊ := by rw [show 2*(2*M) = 4*M by ring]
  have hl : ⌊M⌋₊ ≤ ⌊2*M⌋₊ := by
    rcases le_total 0 M with h|h
    · exact Nat.floor_mono (by linarith)
    rw [Nat.floor_of_nonpos h]
    omega
  have hu : ⌊2*M⌋₊ ≤ ⌊4*M⌋₊ := by
    rcases le_total 0 M with h|h
    · exact Nat.floor_mono (by linarith)
    rw [Nat.floor_of_nonpos (by linarith : 2*M ≤ 0)]
    omega
  simp only [sourceBand,box,mem_Ioc,mem_union]
  omega

theorem discrepancy_bands (M : ℝ) (a : ℤ) (W Q : ℝ) (I : Finset ℕ) (u v : ℕ → ℂ) :
    discrepancy a W Q I (sourceBand M) u v ≤ discrepancy a W Q I (box M) u v +
      discrepancy a W Q I (box (2*M)) u v := by
  refine total_split fun q _ => ?_
  simp only [entry,bands_eq,sum_union (bands_disjoint _),mul_add,sum_add_distrib]

theorem cycle_agreement [NeZero P] (hu : 0 < U) (hv : 0 < V) (huv : U*V = M)
    (hp : 4*M < P) (u v : ℕ → ℂ) (W Ψ : ℝ → ℂ) (hm : m ∈ sourceBand M) :
    productSeq U V u v m =
      sampled (errorCycle P M U V (liftSeq u) (liftSeq v) W Ψ) m +
      Model.standard M U V (liftSeq u) (liftSeq v) W Ψ m := by
  have he : m < P := by
    exact_mod_cast ((mem_sourceBand (by rw [← huv];positivity)).mp hm).2.trans_lt hp
  rw [← huv] at hp hm
  rw [product_cycle hu hv hp u v hm,sampled,errorCycle,Pi.sub_apply,Model.standardCycle,
    ZMod.val_cast_of_lt he,sub_add_cancel]

def triple (a : ℤ) (W Q U V N : ℝ) (u v G : ℕ → ℂ) :=
  ∑ q ∈ moduli a Q, ‖∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    u i * v j * chiDelta W q (target a q) (i*j*n)‖

theorem triple_eq (hu : 0 < U) (hv : 0 < V) (huv : U*V = M) (a : ℤ)
    (W Q N : ℝ) (u v G : ℕ → ℂ) :
    triple a W Q U V N u v G =
      discrepancy a W Q (box N) (sourceBand M) (productSeq U V u v) G := by
  simp only [← huv,discrepancy,total,entry,triple]
  refine sum_congr rfl fun q _ => congrArg norm (sum_congr rfl fun n _ => ?_)
  exact congrArg (G n * ·) (product_apply hu hv u v (fun z => chiDelta W q (target a q) (z*n))).symm

end Central

end
end
end Complements
