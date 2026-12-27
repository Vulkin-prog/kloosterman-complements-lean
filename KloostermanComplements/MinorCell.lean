module

public import KloostermanComplements.SmallDenominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local multiplicity on the smaller side of a bilinear sum -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace FourierModel

open Plane Rows Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter
open scoped BigOperators ComplexConjugate

variable {p R q d l r i j g k w z : ℕ} [NeZero p] {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ}
open PrimeVariance PrimeVariance.Height

def orbit (ξ : ℝ) (i : ℕ) := Int.fract (i*ξ)

theorem coincidence (hq : 0 < q)
    (he : binNumber q (orbit ξ) i = binNumber q (orbit ξ) j) :
    Near (((i:ℤ)-j:ℤ)*ξ) (1/(q:ℝ)) := by
  have hp := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg (i*ξ)))
  have ht := Nat.lt_floor_add_one (q*Int.fract (i*ξ))
  unfold binNumber orbit at he
  rw [he] at hp ht
  have hj := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (Int.fract_nonneg (j*ξ)))
  have hw := Nat.lt_floor_add_one (q*Int.fract (j*ξ))
  refine ⟨⌊i*ξ⌋-⌊j*ξ⌋,?_⟩
  rw [Int.cast_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [show ((i:ℝ)-j)*ξ-((⌊i*ξ⌋:ℝ)-⌊j*ξ⌋) = Int.fract (i*ξ)-Int.fract (j*ξ) by
    unfold Int.fract;ring]
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show (0:ℝ) < q by positivity)]
  rw [← abs_mul,abs_le]
  constructor <;> linarith

theorem gap_le (hi : Block I U) (ha : i ∈ I) (hb : j ∈ I) :
    |(((i:ℤ)-j:ℤ):ℝ)| ≤ U := by
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le]
  obtain ⟨hu,hv⟩ := hi i ha
  obtain ⟨hc,hd⟩ := hi j hb
  constructor <;> linarith

theorem Minor.cell (hξ : Minor (U*V) R ξ) (hr : 0 < R) (hu : (R:ℝ) ≤ U)
    (hv : U ≤ V) (hl : 4*V ≤ L) (hi : Block I U)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Near (((i:ℤ)-j:ℤ)*ξ) (1/L)) :
    (I.card:ℝ) ≤ 12*(U/R) := by
  have hr' : (0:ℝ) < R := by positivity
  have hu' := hr'.trans_le hu
  have h : 1 ≤ U/R := (one_le_div hr').mpr hu
  by_cases he : ∀ i ∈ I, ∀ j ∈ I, (i:ℤ) ≠ j → (R:ℝ) ≤ |(i:ℝ)-j|
  · have hs : Ways I (fun i => (i:ℤ)) (6*(2*(U/R))) := by
      apply separated _ hr' (by linarith)
      · intro i hi'
        rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc,div_mul_cancel₀ _ hr'.ne']
        exact (hi i hi').2
      simpa only [Int.cast_natCast] using he
    exact (hs.finish (fun _ _ _ _ hz => by exact_mod_cast hz)).trans_eq (by ring)
  push Not at he
  obtain ⟨i,hi',j,hj,hne,hgap⟩ := he
  have hsmall : |(((i:ℤ)-j:ℤ):ℝ)| ≤ R := by
    simpa only [Int.cast_sub,Int.cast_natCast] using hgap.le
  have hs : Ways I (fun k => (k:ℤ)-j) (6*(U/R)) := by
    apply separated _ (show (0:ℝ) < 1 by norm_num) h
    · intro k hk
      rw [mul_one]
      exact hξ.diameter hr hu' (hu'.trans_le hv) hv hl
        (gap_le hi hi' hj) (gap_le hi hk hj) (sub_ne_zero.mpr hne)
        hsmall (hc i hi' j hj) (hc k hk j hj)
    intro k _ u _ hku
    rw [← Int.cast_sub]
    exact_mod_cast (show 1 ≤ |((k:ℤ)-j)-(u-j)| from abs_pos.mpr (sub_ne_zero.mpr hku))
  exact (hs.finish fun _ _ _ _ he => Nat.cast_injective (sub_left_inj.mp he)).trans (by linarith)

end FourierModel

end
end
end Complements
