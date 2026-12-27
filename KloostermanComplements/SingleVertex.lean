module

public import KloostermanComplements.RationalPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering an approximation with just one row denominator -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}

variable {t : ℝ} (p : Piece M N Z b a t)

theorem Piece.single (hb : 1 ≤ B) (hz : 41*B^2 ≤ Z) (hm : 0 < M) (hn : M ≤ N)
    (hg : |p.gamma| ≤ 40*B^2*Z^3/N) : Simple Z (Z^41/(M*N)) t := by
  have hb' := zero_lt_one.trans_le hb
  have hz1 : 1 ≤ Z := (one_le_pow₀ (n := 2) hb).trans (by linarith [sq_nonneg B])
  have hz' := zero_lt_one.trans_le hz1
  have ha := (mem_dyad.mp p.row).1
  have ap := hm.trans ha
  have np := hm.trans_le hn
  have hr : |p.r| ≤ (41*B^2*Z^3/N)/M := by
    refine (le_div_iff₀ hm).mpr ?_
    have he : |p.r| * (a:ℝ) = |p.gamma+p.e| := by
      unfold gamma
      rw [sub_add_cancel,abs_mul,abs_of_pos ap,mul_comm]
    have hi : Z ≤ B^2*Z^3 := (le_self_pow₀ hz1 (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb))
    refine (mul_le_mul_of_nonneg_left ha.le (abs_nonneg _)).trans ?_
    rw [he]
    refine ((abs_add_le ..).trans (add_le_add hg (p.window.trans
      (div_le_div_of_nonneg_right hi np.le)))).trans_eq (by ring)
  have he : |p.q*p.r| ≤ Z^41/(M*N) := by
    rw [abs_mul,abs_of_pos p.qp]
    refine (mul_le_mul p.upper hr (abs_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith
  exact ⟨p.q,p.pq,p.upper,(p.rational.add (Near.abs he)).change (by ring) (by simp)⟩

end Rows

end
end
end Complements
