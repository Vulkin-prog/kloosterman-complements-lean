module

public import KloostermanComplements.Readings
public import KloostermanComplements.PowerBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A period for all integrality, coprimality and lifting tests -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Valid (w : Setting) (D : ℤ) (v : Tag) : Prop where
  d : D ≠ 0
  l : v.ell ≠ 0
  p : v.one.p ≠ 0
  p' : v.two.p ≠ 0
  r : v.one.r ≠ 0
  r' : v.two.r ≠ 0
  minor : Cap w.K 1 D
  ell : Cap w.K 1 v.ell
  prime : Cap w.K 1 v.one.p
  prime' : Cap w.K 1 v.two.p
  ratio : Cap w.K 1 v.one.r
  ratio' : Cap w.K 1 v.two.r
  k : Cap w.K 2 v.one.k
  k' : Cap w.K 2 v.two.k

namespace Tag
variable (v : Tag) (a D : ℤ)

def denominators := D*v.ell*v.one.p*v.two.p*v.one.r*v.two.r
def tests := a*v.ell*v.one.p*v.two.p*(v.one.r*v.one.r)*(v.two.r*v.two.r)
def period := v.denominators D*v.tests a

theorem q_div : (v.qCoord a D).d ∣ v.denominators D :=
  ⟨v.ell*v.one.p*v.two.p*v.one.r*v.two.r,by unfold qCoord denominators;dsimp;ring⟩

theorem Q_div : (v.QCoord a D).d ∣ v.denominators D :=
  ⟨v.one.p*v.two.p*v.one.r*v.two.r,by unfold QCoord denominators;dsimp;ring⟩

theorem n_div : (v.nCoord a D v.one).d ∣ v.denominators D :=
  ⟨v.ell*v.one.p*v.two.p*v.two.r,by unfold nCoord denominators;dsimp;ring⟩

theorem n'_div : (v.nCoord a D v.two).d ∣ v.denominators D :=
  ⟨v.ell*v.one.p*v.two.p*v.one.r,by unfold nCoord denominators;dsimp;ring⟩

theorem t_div : (v.tCoord a D).d ∣ v.denominators D :=
  ⟨v.two.p*v.two.r,by simp only [tCoord,leftDen,denominators];ring⟩

theorem t'_div : (v.t'Coord a D).d ∣ v.denominators D :=
  ⟨v.one.p*v.one.r,by simp only [t'Coord,rightDen,denominators];ring⟩

end Tag

structure TestMod (a ell : ℤ) (p : RowTag) (R : ℤ) : Prop where
  fixed : a ∣ R
  common : ell ∣ R
  aux : p.p ∣ R
  square : p.r^2 ∣ R

theorem TestMod.single {a ell R : ℤ} {p : RowTag} (h : TestMod a ell p R) : p.r ∣ R :=
  dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) h.square

theorem first_mod (v : Tag) (a : ℤ) : TestMod a v.ell v.one (v.tests a) := by
  constructor
  · exact ⟨v.ell*v.one.p*v.two.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.one.p*v.two.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.ell*v.two.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.ell*v.one.p*v.two.p*v.two.r^2,by unfold Tag.tests;ring⟩

theorem last_mod (v : Tag) (a : ℤ) : TestMod a v.ell v.two (v.tests a) := by
  refine ⟨(first_mod v a).fixed,(first_mod v a).common,?_,?_⟩
  · exact ⟨a*v.ell*v.one.p*v.one.r^2*v.two.r^2,by unfold Tag.tests;ring⟩
  · exact ⟨a*v.ell*v.one.p*v.two.p*v.one.r^2,by unfold Tag.tests;ring⟩

variable {w : Setting} {v : Tag} {D : ℤ} {z : Duo}

theorem Selected.valid (h : Selected w z) : Valid w (minor w z) (tag w z) :=
  ⟨h.ne,h.first.right.ppos.ne',h.first.left.ppos.ne',h.last.left.ppos.ne',
    h.first.rnz,h.last.rnz,h.cap_d,h.first.right.cap_p,h.first.left.cap_p,h.last.left.cap_p,
    h.first.cap_r,h.last.cap_r,h.first.cap_k,h.last.cap_k⟩

theorem Valid.period_small (h : Valid w D v) : Cap w.K 14 (v.period w.a D) :=
  (((((h.minor.mul h.ell).mul h.prime).mul h.prime').mul h.ratio).mul h.ratio').mul
    (((((w.cap_a.mul h.ell).mul h.prime).mul h.prime').mul
      (h.ratio.mul h.ratio)).mul (h.ratio'.mul h.ratio'))

theorem Valid.period_ne (h : Valid w D v) : v.period w.a D ≠ 0 := by
  simp [Tag.period,Tag.denominators,Tag.tests,h.d,h.l,h.p,h.p',h.r,h.r',w.ne]

end Amplification

end
end
end Complements
