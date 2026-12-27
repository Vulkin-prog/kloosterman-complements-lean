module

public import KloostermanComplements.SampleSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The good part of the first square and its congruence identities -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {e y : Link}

def apart (e : Link) :=
  productDiff e ≠ 0 ∧ e.1.p ≠ e.2.p ∧ ¬ e.1.p ∣ e.2.q ∧ ¬ e.2.p ∣ e.1.q

def regular (w : Setting) (e : Link) :=
  w.L/w.H ≤ |(ratio e:ℝ)| ∧ (e.1.m.gcd (ratio e):ℝ) ≤ w.H

def retained (w : Setting) := (links w).filter fun e => apart e ∧ regular w e

structure Good (w : Setting) (e : Link) : Prop extends Linked w e where
  diff : productDiff e ≠ 0
  distinct : e.1.p ≠ e.2.p
  left_prime : ¬ e.1.p ∣ e.2.q
  right_prime : ¬ e.2.p ∣ e.1.q
  long : w.L/w.H ≤ |(ratio e:ℝ)|
  reduced : (e.1.m.gcd (ratio e):ℝ) ≤ w.H

@[simp] theorem mem_retained : e ∈ retained w ↔ Good w e := by
  rw [retained,mem_filter,mem_links]
  exact ⟨fun ⟨h,⟨a,b,c,d⟩,f,g⟩ => ⟨h,a,b,c,d,f,g⟩,
    fun h => ⟨h.toLinked,⟨h.diff,h.distinct,h.left_prime,h.right_prime⟩,h.long,h.reduced⟩⟩

namespace Linked
variable (h : Linked w e)
include h

theorem identity : ratio e * e.1.n = e.1.q*e.1.p - e.2.q*e.2.p :=
  Int.ediv_mul_cancel h.congr

theorem right_rel : e.2.q ∣ e.2.m*e.1.n-w.a := by rw [h.common];exact h.right.rel

theorem second_identity :
    e.1.q*companion w e = e.2.q*e.2.p*e.1.m+w.a*ratio e :=
  second_eq h.identity h.left.rel

theorem offset_identity :
    ratio e*(e.1.p*e.2.m-companion w e) = e.2.q*offset w e :=
  slope_eq h.identity h.second_identity h.right_rel h.right.cop

omit h in
theorem eliminates : ratio e ∣ e.1.p*e.1.m-companion w e := by
  unfold companion second
  rw [sub_sub_cancel]
  exact dvd_mul_right _ _

theorem q_relation : e.1.q*(e.1.p*e.1.m-companion w e) = ratio e*(e.1.m*e.1.n-w.a) :=
  (quotient_eq h.identity h.second_identity).symm

end Linked

namespace Good
variable (h : Good w e)
include h

theorem rnz : ratio e ≠ 0 := by
  intro he
  exact h.diff (by rw [productDiff,← h.identity,he,zero_mul])

theorem coprime_prime : ¬ e.1.p ∣ ratio e := by
  intro hd
  have he := dvd_mul_of_dvd_left hd e.1.n
  rw [h.identity] at he
  have hb := (h.left.prime.dvd_or_dvd
    ((dvd_sub_right (dvd_mul_left _ _)).mp he)).resolve_left h.left_prime
  rw [h.left.prime.dvd_prime_iff_associated h.right.prime,Int.associated_iff_natAbs,
    Int.natAbs_eq_natAbs_iff] at hb
  have hl := h.left.ppos
  have hr := h.right.ppos
  exact h.distinct (by omega)

theorem final_test :
    ratio e^2 ∣ e.1.q * offset w e + ratio e * e.2.p * (e.1.m-e.2.m) :=
  (right_test h.right.qpos.ne' h.rnz h.identity h.second_identity h.offset_identity).mp h.right_rel

theorem not_equal : e.1.p*e.1.m-companion w e ≠ 0 := by
  have ha := w.small
  have hm := h.left.mpos
  have hn := h.left.nsize.1
  have he : w.x < (e.1.n:ℝ) :=
    (w.xpow (n := 2) (by decide)).trans_lt ((w.lower_le (by decide)).trans_lt hn)
  have hz : w.a < e.1.m*e.1.n := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left h.left.npos.le hm)
    exact_mod_cast ((le_abs_self _).trans ha).trans_lt he
  intro hi
  have hh := h.q_relation
  rw [hi,mul_zero] at hh
  exact (mul_ne_zero h.rnz (sub_ne_zero.mpr hz.ne')) hh.symm

end Good

end Amplification

end
end
end Complements
