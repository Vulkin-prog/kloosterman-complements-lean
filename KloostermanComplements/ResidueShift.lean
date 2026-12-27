module

public import KloostermanComplements.LinearTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring integer solutions of linear equations between residue classes -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Shift (d : ℕ) (u v : Frame) : Prop where
  left : red d u.1 = red d v.1
  right : red d u.2 = red d v.2

variable {u v : Frame} {d : ℕ} {R z y a : ℤ}

theorem dot_shift (f : Point) {x y : Point} (h : red d x = red d y) :
    dot f x ≡ dot f y [ZMOD (d:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have hx : (x.1:ZMod d) = y.1 := (Prod.mk.inj h).1
  have hy : (x.2:ZMod d) = y.2 := (Prod.mk.inj h).2
  simp only [dot,Int.cast_add,Int.cast_mul,hx,hy]

theorem Coord.moves {c : Coord} (he : c.reads u z) (h : Shift d u v)
    (hd : c.d*R ∣ (d:ℤ)) :
    ∃ t : ℤ, c.reads v t ∧ z ≡ t [ZMOD R] := by
  have hh : c.value u ≡ c.value v [ZMOD c.d*R] :=
    Int.ModEq.of_dvd hd ((dot_shift c.a h.left).add (dot_shift c.b h.right))
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hh
  refine ⟨z+R*k,?_,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩
  unfold reads at he ⊢
  linarith

theorem gcd_shift_dvd (h : z ≡ y [ZMOD a]) : z.gcd a ∣ y.gcd a := by
  have hc := Int.ModEq.of_dvd (Int.gcd_dvd_right z a) h
  exact Int.dvd_gcd (hc.dvd_iff.mp (Int.gcd_dvd_left z a)) (Int.gcd_dvd_right z a)

theorem gcd_shift (h : z ≡ y [ZMOD a]) : z.gcd a = y.gcd a :=
  Nat.dvd_antisymm (gcd_shift_dvd h) (gcd_shift_dvd h.symm)

theorem coprime_shift (h : z ≡ y [ZMOD a]) (he : IsCoprime z a) : IsCoprime y a := by
  rw [Int.isCoprime_iff_gcd_eq_one,← gcd_shift h]
  exact Int.isCoprime_iff_gcd_eq_one.mp he

theorem shift_box {c : Coord} {M : ℝ} (he : c.reads u z) (hn : c.d ≠ 0)
    (h : Shift d u v) (hd : c.d*R ∣ (d:ℤ)) (hi : inside (c.cuts M) v.1 v.2) :
    ∃ t : ℤ, c.reads v t ∧ z ≡ t [ZMOD R] ∧ t ∈ dyad M := by
  obtain ⟨t,ht,hr⟩ := Coord.moves he h hd
  exact ⟨t,ht,hr,(c.dyadic hn ht).mp hi⟩

end Amplification

end
end
end Complements
