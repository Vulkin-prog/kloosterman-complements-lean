module

public import KloostermanComplements.Fits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral transfer of all recovered variables at a common period -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Congruent (R : ℤ) (x u : Frame) (s t : Values) : Prop where
  q : s.q ≡ t.q [ZMOD R]
  Q : s.Q ≡ t.Q [ZMOD R]
  n : s.n ≡ t.n [ZMOD R]
  n' : s.n' ≡ t.n' [ZMOD R]
  left : s.t ≡ t.t [ZMOD R]
  right : s.t' ≡ t.t' [ZMOD R]
  b : x.1.1 ≡ u.1.1 [ZMOD R]
  b' : x.1.2 ≡ u.1.2 [ZMOD R]
  m : x.2.1 ≡ u.2.1 [ZMOD R]
  m' : x.2.2 ≡ u.2.2 [ZMOD R]

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo} {u : Frame} {t : Values}
variable {d : ℕ} {x : Frame} {s : Values}

theorem Fits.move (h : Fits w D v x s) (hs : Shift d x u) (hp : v.period w.a D ∣ (d:ℤ)) :
    ∃ t, Fits w D v u t ∧ Congruent (v.tests w.a) x u s t := by
  have hc {c : Coord} (he : c.d ∣ v.denominators D) : c.d*v.tests w.a ∣ (d:ℤ) :=
    dvd_trans (mul_dvd_mul_right he _) hp
  obtain ⟨q,hq,eq⟩ := Coord.moves h.q hs (hc (v.q_div w.a D))
  obtain ⟨Q,hQ,eQ⟩ := Coord.moves h.Q hs (hc (v.Q_div w.a D))
  obtain ⟨n,hn,en⟩ := Coord.moves h.n hs (hc (v.n_div w.a D))
  obtain ⟨n',hn',en'⟩ := Coord.moves h.n' hs (hc (v.n'_div w.a D))
  obtain ⟨t,ht,et⟩ := Coord.moves h.left hs (hc (v.t_div w.a D))
  obtain ⟨t',ht',et'⟩ := Coord.moves h.right hs (hc (v.t'_div w.a D))
  have hd : v.tests w.a ∣ (d:ℤ) := dvd_trans (dvd_mul_left _ (v.denominators D)) hp
  have he {a b : ℤ} (hab : (a:ZMod d) = b) : a ≡ b [ZMOD v.tests w.a] :=
    Int.ModEq.of_dvd hd ((ZMod.intCast_eq_intCast_iff a b d).mp hab)
  exact ⟨⟨q,Q,n,n',t,t'⟩,⟨hq,hQ,hn,hn',ht,ht'⟩,⟨eq,eQ,en,en',et,et',
    he (Prod.mk.inj hs.left).1,he (Prod.mk.inj hs.left).2,
    he (Prod.mk.inj hs.right).1,he (Prod.mk.inj hs.right).2⟩⟩

end Amplification

end
end
end Complements
