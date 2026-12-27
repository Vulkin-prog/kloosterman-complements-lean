module

public import KloostermanComplements.ReadFourier
public import FreeNumerator.Logs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Move the conductor cutoff by one interval -/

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
open FreeNumerator.Conduct (twistI chare chare_nn fixed_band in_window)
variable {s : Finset ℕ}

def bandEntry (a : ℤ) (s : Finset ℕ) (I J : Finset ℕ) (F G : ℕ → ℂ) (q : ℕ) :=
  (q.totient:ℂ)⁻¹ * ∑ χ ∈ pool s q,
    conj (χ (target a q)) * twistI F J χ * twistI G I χ

theorem complementary (hw : W ≤ D) [NeZero q] (c m n : ℕ) :
    chiDelta W q c (m*n) = chiDelta D q c (m*n) +
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ pool (FreeNumerator.Conduct.window W D) q,
        conj (χ c) * χ m * χ n := by
  have he : (∑ χ : DC q with (χ.conductor:ℝ) ≤ D, zeta c (m*n) χ) =
      (∑ χ : DC q with (χ.conductor:ℝ) ≤ W, zeta c (m*n) χ) +
      ∑ χ ∈ pool (FreeNumerator.Conduct.window W D) q, conj (χ c) * χ m * χ n := by
    simp only [pool,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun χ _ => ?_
    have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
    simp only [in_window hp,zeta,Nat.cast_mul,map_mul]
    by_cases h : (χ.conductor:ℝ) ≤ W
    · simp [h,h.trans hw,h.not_gt]
    simp [h,lt_of_not_ge h,mul_assoc]
  rw [chiDelta,chiDelta,he,mul_add]
  ring

theorem band_change (a : ℤ) [NeZero q] (hw : W ≤ D) (I J : Finset ℕ) (F G : ℕ → ℂ) :
    entry a W I J F G q = entry a D I J F G q +
      bandEntry a (FreeNumerator.Conduct.window W D) I J F G q := by
  simp only [entry,complementary hw,mul_add,sum_add_distrib]
  congr 1
  simp only [bandEntry,twistI,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem move_cutoff (a : ℤ) (Q : ℝ) (hw : W ≤ D) (I J : Finset ℕ) (F G : ℕ → ℂ) :
    discrepancy a W Q I J F G ≤ discrepancy a D Q I J F G +
      total a Q (bandEntry a (FreeNumerator.Conduct.window W D) I J F G) := by
  refine total_split fun q hq => ?_
  have : NeZero q := ⟨(in_box (to_box hq)).ne'⟩
  exact band_change a hw I J F G

end Central

end
end
end Complements
