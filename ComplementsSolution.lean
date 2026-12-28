module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Units
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import KloostermanComplements

/-! # Kloosterman fractions with weights on linear forms and primes in a fixed residue class

Each proof applies a library theorem directly or transports its input or output structures field by field.
-/
open Finset Real Filter
open scoped BigOperators Classical ComplexConjugate
@[expose] public section
noncomputable section
-- Use the same additive structure on ZMod as the Challenge.
-- The analytic imports of the proof library introduce additional instances.
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! ## 1.2. Fixed nonzero residue, including the maximal error for each modulus -/
namespace KloostermanRecord.FixedPrime
open scoped ArithmeticFunction
variable {a : ℤ} {e : ℝ}
/-- Positive moduli up to Q coprime to a. -/
def classes (a : ℤ) (Q : ℝ) :=
  (Icc 1 ⌊Q⌋₊).filter (fun q => q.Coprime a.natAbs)
/-- Primes up to y. -/ def primes (y : ℝ) := (Icc 1 ⌊y⌋₊).filter Nat.Prime
/-- Primes up to y in the class of a modulo q. -/
def piAP (a : ℤ) (y : ℝ) (q : ℕ) : ℝ :=
  ((primes y).filter (fun p : ℕ => (q:ℤ) ∣ (p:ℤ)-a)).card
/-- Sum of von Mangoldt weights up to y in that class. -/
def psiAP (a : ℤ) (y : ℝ) (q : ℕ) :=
  ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n : ℕ => (q:ℤ) ∣ (n:ℤ)-a), Λ n
/-- Error relative to π(y)/φ(q). -/
def piError (a : ℤ) (y : ℝ) (q : ℕ) :=
  piAP a y q - (primes y).card / (q.totient:ℝ)
/-- Error relative to y/φ(q). -/ def error (F : ℝ → ℕ → ℝ) (y : ℝ) (q : ℕ) := F y q - y / (q.totient:ℝ)
/-- Largest absolute error on [2,X] for this q. -/
def supError (G : ℝ → ℕ → ℝ) (X : ℝ) (q : ℕ) :=
  sSup ((fun y => |G y q|) '' Set.Icc 2 X)
/-- The sum of the suprema up to level b saves every fixed power of the logarithm. -/
def Maximal (a : ℤ) (b : ℝ) (G : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
    ∑ q ∈ classes a (X^b), supError G X q ≤ C*X/(log X)^A

/-- Both maximal estimates with the original gain of 10⁻¹⁷ over one half. -/
theorem theorem_1_2 (ha : a ≠ 0) :
    Maximal a ((1:ℝ)/2 + 1/100000000000000000) (piError a) ∧
    Maximal a ((1:ℝ)/2 + 1/100000000000000000) (error (psiAP a)) :=
  Complements.FixedPrime.theorem_1_2 ha

/-- Both maximal estimates with thirteen times the original gain. -/
theorem theorem_1_2_thirteen (ha : a ≠ 0) :
    Maximal a ((1:ℝ)/2 + 13/100000000000000000) (piError a) ∧
    Maximal a ((1:ℝ)/2 + 13/100000000000000000) (error (psiAP a)) :=
  Complements.FixedPrime.theorem_1_2_thirteen ha

/-- Every nonnegative level strictly below 1/2 + (2877/22) × 10⁻¹⁸. -/
theorem theorem_1_2_stronger (ha : a ≠ 0) (he₀ : 0 ≤ e)
    (he : e < (1:ℝ)/2 + 2877/22000000000000000000) :
    Maximal a e (piError a) ∧ Maximal a e (error (psiAP a)) :=
  Complements.FixedPrime.theorem_1_2_stronger ha he₀ he
end KloostermanRecord.FixedPrime

/-! ## 1.1 and 2.1. Kloosterman fractions and columns of fixed determinant -/
namespace KloostermanRecord
variable {R : Type*} [CommRing R]
/-- The phase exp(2πiu). -/ def additive (u : ℝ) : ℂ := Complex.exp (u * (2 * Real.pi * Complex.I))
/-- Two by two determinant. -/ def det (x y : R × R) := x.1*y.2 - x.2*y.1
/-- Coordinate pairing. -/ def dot (l x : R × R) := l.1*x.1 + l.2*x.2
end KloostermanRecord

namespace KloostermanRecord.Plane
variable {r : ℕ} {σ κ : ℝ}
/-- A lattice point. -/ abbrev Point := ℤ × ℤ
/-- A pair of residues. -/ abbrev Residue (p : ℕ) := ZMod p × ZMod p
/-- Real coordinates. -/ def realPt (p : Point) : ℝ × ℝ := ((p.1:ℝ),(p.2:ℝ))
/-- Symmetric integer interval. -/ def axis (L : ℝ) : Finset ℤ := Icc (-⌊L⌋) ⌊L⌋
/-- Lattice square of radius L. -/ def square (L : ℝ) : Finset Point := axis L ×ˢ axis L
/-- Every segment with endpoints in the set contains all its lattice points in the set. -/
def Filled (s : Finset Point) : Prop :=
  ∀ ⦃p⦄, p ∈ s → ∀ ⦃q⦄, q ∈ s → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∀ z, realPt z = a • realPt p + b • realPt q → z ∈ s
/-- Lattice points of Ω in (Y,2Y]². -/
def window (Y : ℝ) (Ω : Set (ℝ × ℝ)) :=
  (square (2*Y)).filter fun v =>
    realPt v ∈ Ω ∩ (Set.Ioc Y (2*Y) ×ˢ Set.Ioc Y (2*Y))
/-- The two coordinates are coprime. -/ def primitive (x : Point) := IsCoprime x.1 x.2
/-- Primitive points of s. -/ def visible (s : Finset Point) : Finset Point := s.filter primitive
/-- Maximum absolute coordinate. -/ def size (x : Point) : ℝ := max |(x.1:ℝ)| |(x.2:ℝ)|
/-- Coordinate reduction modulo p. -/ def red (p : ℕ) (x : Point) : Residue p := ((x.1:ZMod p),(x.2:ZMod p))
/-- Each weight has modulus at most one. -/ def small (f : Fin r → ℤ → ℂ) : Prop := ∀ i z, ‖f i z‖ ≤ 1
/-- Product of weights evaluated on the prescribed linear forms. -/
def factor (A : Fin r → Point) (f : Fin r → ℤ → ℂ) (x : Point) : ℂ :=
  ∏ i, f i (dot (A i) x)
/-- The scale 4⁻ʳ. -/ def invOrder (r : ℕ) := ((4:ℝ)^r)⁻¹
/-- The original saving. -/ def rho (r : ℕ) := 1/(7*4^r:ℝ)
/-- Improved inverse sum saving. -/ def inverseGain (r : ℕ) := invOrder r/5
/-- Improved column saving. -/ def columnGain (r : ℕ) := 4*invOrder r/25
/-- Uniform cancellation by Y^σ for inverse frequencies up to Y^(2−κ). -/
def InverseBound (r : ℕ) (σ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (k : ℤ)
    (l : Fin r → Point) (f : Fin r → ℤ → ℂ) (Ω : Set (ℝ × ℝ)) (u : Point → ℤ),
    1 ≤ Y → 1 ≤ |k| → |(k:ℝ)| ≤ Y^(2-κ) →
    (∀ i, l i ≠ 0) → (∀ i, size (l i) ≤ Y^(1/12:ℝ)) → small f → Convex ℝ Ω →
    (∀ v ∈ visible (window Y Ω), v.2*u v ≡ 1 [ZMOD v.1]) →
    ‖∑ v ∈ visible (window Y Ω),
      additive ((k:ℝ) * (u v:ℝ) / v.1) * factor l f v‖ ≤ C * Y^(2-σ)

/-- The original inverse sum estimate. -/
theorem theorem_1_1 (hr : 0 < r) : InverseBound r (rho r) (5*rho r/2) :=
  Complements.Plane.theorem_1_1 hr

/-- Saving 4⁻ʳ/5 with the frequency range enlarged. -/
theorem theorem_1_1_stronger (hr : 0 < r) :
    InverseBound r (inverseGain r) (13*invOrder r/64) :=
  Complements.Plane.theorem_1_1_stronger hr

/-- Joint range of the saving σ and the frequency loss κ. -/
theorem theorem_1_1_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*24*(2+invOrder r) < 11*invOrder r) (hk : σ < κ) :
    InverseBound r σ κ :=
  Complements.Plane.theorem_1_1_range hr hs hσ hk
/-- A coordinate quotient or the orthogonal projection ratio, with a large denominator. -/
def Allowed (T : ℝ) (v u : Point) (t : ℝ) : Prop :=
  (T ≤ |(v.1:ℝ)| ∧ t = (u.1:ℝ) / v.1) ∨
  (T ≤ |(v.2:ℝ)| ∧ t = (u.2:ℝ) / v.2) ∨
  (T ≤ size v ∧ t = ((dot v u:ℤ):ℝ) / (dot v v:ℤ))
/-- Weighted primitive columns with determinant D, prescribed residues and a choice of phase. -/
def ColumnBound (r : ℕ) (h b σ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (Y : ℝ) (d : ℕ) [NeZero d] (k D : ℤ)
    (l : Fin r → Point) (f : Fin r → ℤ → ℂ) (A : Residue d → ℂ)
    (β : Residue d → Residue d) (w : Point → Point) (t : Point → ℝ)
    (s : Finset Point),
    1 ≤ Y → (d:ℝ) ≤ Y^b → 1 ≤ |k*D| → |((k*D:ℤ):ℝ)| ≤ Y^(2-κ) →
    (∀ i, l i ≠ 0) → (∀ i, size (l i) ≤ Y^(1/12:ℝ)) →
    small f → (∀ a, ‖A a‖ ≤ 1) → Filled s → s ⊆ square (2*(Y^h*Y)) →
    (∀ v ∈ visible s, det v (w v) = D ∧ red d (w v) = β (red d v)) →
    (∀ v ∈ visible s, Allowed (Y/Y^h) v (w v) (t v)) →
    ‖∑ v ∈ visible s, A (red d v) * additive ((k:ℝ)/d*t v) * factor l f v‖ ≤ C * Y^(2-σ)

/-- The column estimate of the first edition. -/
theorem proposition_2_1 (hr : 0 < r) :
    ColumnBound r (rho r/16) (1/12) (rho r) (5*rho r/2) :=
  Complements.Plane.proposition_2_1 hr

/-- Saving 4 × 4⁻ʳ/25, with larger windows and frequencies. -/
theorem proposition_2_1_stronger (hr : 0 < r) :
    ColumnBound r (columnGain r/16) (1/12) (columnGain r) (41*invOrder r/200) :=
  Complements.Plane.proposition_2_1_stronger hr

/-- Continuous range of admissible column savings and frequencies. -/
theorem proposition_2_1_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*(216+105*invOrder r) < 40*invOrder r) (hk : 5*σ/4 < κ) :
    ColumnBound r (σ/16) (1/12) σ κ :=
  Complements.Plane.proposition_2_1_range hr hs hσ hk
end KloostermanRecord.Plane

/-! ## 3.1. Cubic uniformity and four rational linear forms -/
namespace KloostermanRecord.Cubes
variable {H : Type*} [AddCommGroup H] [Fintype H]
/-- Product with the conjugate translate. -/
def multiplicativeDerivative (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))
/-- Recursive normalized cube product of order j. -/
def gowersMoment : ℕ → (H → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | j + 1, f => 𝔼 h, gowersMoment j (multiplicativeDerivative f h)
/-- The real 2ʲ-th root of the cube moment. -/
def gowersNorm (j : ℕ) (f : H → ℂ) : ℝ :=
  (gowersMoment j f).re ^ (((2 ^ j : ℕ) : ℝ)⁻¹)
end KloostermanRecord.Cubes

namespace KloostermanRecord.Plane.Columns
open Cubes
variable {d p : ℕ} {c ε : ℝ}
/-- The numerator and denominator have height at most H. -/
def low (H : ℝ) (q : ℚ) := |(q.num:ℝ)| ≤ H ∧ (q.den:ℝ) ≤ H
/-- A strict affine inequality on a pair of columns. -/
structure Face where
  a : Point
  b : Point
  k : ℤ
/-- Height bound on the two normal vectors. -/ def Face.low (H : ℝ) (f : Face) := size f.a ≤ H ∧ size f.b ≤ H
/-- The columns obey the inequality. -/
def Face.contains (f : Face) (v w : Point) := dot f.a v + dot f.b w < f.k
/-- Intersection of the half spaces. -/ def inside (F : Finset Face) (v w : Point) := ∀ f ∈ F, f.contains v w
/-- Residue weights of modulus at most one. -/ def unit (g : Residue d → Residue d → ℂ) := ∀ a β, ‖g a β‖ ≤ 1
/-- Residue weight cut down by the inequalities. -/
def mask (F : Finset Face) (g : Residue d → Residue d → ℂ) (v w : Point) :=
  if inside F v w then g (red d v) (red d w) else 0
/-- Euclidean length. -/ def length (v : Point) := √((dot v v:ℤ):ℝ)
/-- Size constraints on the support of the mask. -/
def lengths (Y H : ℝ) (F : Finset Face) (g : Residue d → Residue d → ℂ) :=
  ∀ v w, mask F g v w ≠ 0 → Y/H ≤ length v ∧ length v ≤ H*Y ∧ length w ≤ H*Y
/-- Four rational linear forms with bounded weights on the prime field. -/
structure Forms (p : ℕ) where
  l : Fin 4 → ℚ × ℚ
  f : Fin 4 → ZMod p → ℂ
  unit : ∀ i x, ‖f i x‖ ≤ 1
variable (G : Forms p)
/-- Bounded rational heights and pairwise independence. -/
def Forms.axes (H : ℝ) :=
  (∀ i, low H (G.l i).1 ∧ low H (G.l i).2) ∧
  ∀ i j, i ≠ j → det (G.l i) (G.l j) ≠ 0
/-- Value of form i on v. -/
def Forms.evaluate (i : Fin 4) (v : Point) :=
  (G.l i).1*v.1 + (G.l i).2*v.2
/-- Read g on integers in the open centred interval of length p and use zero elsewhere. -/
def readCentered (g : ZMod p → ℂ) (t : ℚ) : ℂ :=
  if h : ∃ z : ℤ, t = z then
    if 2*|h.choose| < (p:ℤ) then g h.choose else 0
  else 0
/-- Weighted determinant sum with four forms of its first column. -/
def sumFour (N : ℝ) (F : Finset Face) (G : Forms p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∑ v ∈ square N, ∑ w ∈ square N with det v w = D,
    mask F g v w * ∏ i, readCentered (G.f i) (G.evaluate i v)
/-- Uniform power saving from a small U³ norm on the first weight. -/
def FourBound (c σ : ℝ) (J : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (Y H : ℝ) (d p : ℕ) [NeZero d] [Fact p.Prime] (D : ℤ)
    (F : Finset Face) (G : Forms p) (g : Residue d → Residue d → ℂ),
    1 ≤ Y → 2 ≤ H → H ≤ Y^(c/16) → (d:ℝ) ≤ H → D ≠ 0 → |(D:ℝ)| ≤ H →
    Y/H ≤ p → (p:ℝ) ≤ H*Y → F.card ≤ J → (∀ f ∈ F, Face.low H f) →
    unit g → lengths Y H F g → G.axes H → gowersNorm 3 (G.f 0) ≤ Y^(-c) →
    ‖sumFour (H*Y) F G D g‖ ≤ C * Y^(2-σ)

private def mapFace (u : Face) : Complements.Plane.Columns.Face := ⟨u.a, u.b, u.k⟩

private def mapForms (u : Forms p) : Complements.Plane.Columns.Forms p := ⟨u.l, u.f, u.unit⟩

private theorem fromColumns {σ : ℝ} {J : ℕ} (h : Complements.Plane.Columns.FourBound c σ J) :
    FourBound c σ J := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro Y L d p hd hp D F G g hY hL hLY hdl hD hDL hlo hhi hF hsmall hu hlen hG hnorm
  let E := F.image mapFace
  have inside_iff (v w : Point) : Complements.Plane.Columns.inside E v w ↔ inside F v w := by
    constructor
    · exact fun h f hf => h _ (mem_image_of_mem mapFace hf)
    · intro h t ht
      obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      exact h f hf
  have masks (v w : Point) :
      Complements.Plane.Columns.mask E g v w = mask F g v w := by
    unfold Complements.Plane.Columns.mask mask
    simp only [inside_iff]
    rfl
  have sums : Complements.Plane.Columns.sumFour (L*Y) E (mapForms G) D g =
      sumFour (L*Y) F G D g := by
    unfold Complements.Plane.Columns.sumFour sumFour
    simp only [masks]
    rfl
  rw [← sums]
  refine H Y L d p D E (mapForms G) g hY hL hLY hdl hD hDL hlo hhi
    (card_image_le.trans hF) ?_ hu ?_ hG hnorm
  · intro t ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact hsmall f hf
  · intro v w h
    exact hlen v w ((masks v w) ▸ h)

/-- Saving c/16. -/
theorem lemma_3_1 (hc : 0 < c) (hc' : c ≤ rho 4/16) (J : ℕ) :
    FourBound c (c/16) J := by
  exact fromColumns (Complements.Plane.Columns.lemma_3_1 hc hc' J)

/-- Any saving strictly below 7c/32. -/
theorem lemma_3_1_stronger (hc : 0 < c) (hc' : c ≤ rho 4/16) (J : ℕ)
    (he : 0 < ε) : FourBound c (7*c/32-ε) J := by
  exact fromColumns (Complements.Plane.Columns.lemma_3_1_stronger hc hc' J he)
end KloostermanRecord.Plane.Columns

/-! ## 4.1. Raw congruence sums with a small cubic norm -/
namespace KloostermanRecord.Amplification
open Plane Cubes
variable {a : ℤ} {δ : ℝ}
/-- Integers in (M,2M]. -/ def dyad (M : ℝ) := Ioc ⌊M⌋ ⌊2*M⌋
/-- Weighted products congruent to a modulo q. -/
def response (M N : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) (q : ℤ) :=
  ∑ n ∈ dyad N, ∑ m ∈ dyad M with q ∣ m*n-a, F m * ξ n
/-- Sum of absolute responses over coprime moduli. -/
def raw (M N Q : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) :=
  ∑ q ∈ dyad Q with IsCoprime q a, ‖response M N a F ξ q‖
/-- Extension of F from the dyad to a bounded function modulo P. -/
structure Model {P : ℕ} (M : ℝ) (F : ℤ → ℂ) (f : ZMod P → ℂ) : Prop where
  lower : 10*M < P
  upper : (P:ℝ) < 20000*M
  unit : ∀ i, ‖f i‖ ≤ 1
  agree : ∀ i ∈ dyad M, f i = F i
/-- A scale between Y^(1−ν) and Y^(1+ν). -/ def inRange (Y ν M : ℝ) := Y^(1-ν) ≤ M ∧ M ≤ Y^(1+ν)
/-- Base exponent. -/ def eta : ℝ := 1/10^17
/-- Initial width. -/ def nu := 5*eta/2
/-- Cubic norm exponent. -/ def cRaw := 280000*eta
/-- Initial saving. -/ def sigma := 2*eta
/-- Uniform bound at large Y for fixed a and three independently chosen scales. -/
def BalancedBound (a : ℤ) (ν c σ : ℝ) :=
  ∀ᶠ Y : ℝ in atTop, ∀ {M N Q : ℝ} {P : ℕ} [Fact P.Prime]
    {F ξ : ℤ → ℂ} {f : ZMod P → ℂ},
    inRange Y ν M → inRange Y ν N → inRange Y ν Q →
    Model M F f → (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
    gowersNorm 3 f ≤ Y^(-c) → raw M N Q a F ξ ≤ Y^(2-σ)
/-- Uniform estimate allowing the nonzero class a to grow and the width to vary. -/
def PowerBound (δ : ℝ) :=
  ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q : ℝ} {P : ℕ} [Fact P.Prime]
    {F ξ : ℤ → ℂ} {f : ZMod P → ℂ},
    a ≠ 0 → |(a:ℝ)| ≤ Y^δ →
    inRange Y (5*δ) M → inRange Y (5*δ) N → inRange Y (5*δ) Q →
    Model M F f → (∀ n ∈ dyad N, ‖ξ n‖ ≤ 1) →
    gowersNorm 3 f ≤ Y^(-(492800*δ)) → raw M N Q a F ξ ≤ Y^(2-11*δ)

private theorem fromBalanced {ν c σ : ℝ}
    (h : Complements.Amplification.BalancedBound a ν c σ) : BalancedBound a ν c σ := by
  refine h.mono ?_
  intro Y H M N Q P hp F ξ f hm hn hq hf hu hg
  exact H hm hn hq ⟨hf.lower, hf.upper, hf.unit, hf.agree⟩ hu hg

/-- The original fixed-class estimate. -/
theorem proposition_4_1 (ha : a ≠ 0) : BalancedBound a nu cRaw sigma := by
  exact fromBalanced (Complements.Amplification.proposition_4_1 ha)

/-- Wider scales and a larger saving at the original norm threshold. -/
theorem proposition_4_1_stronger (ha : a ≠ 0) :
    BalancedBound a (125*eta/44) cRaw (25*eta/4) := by
  exact fromBalanced (Complements.Amplification.proposition_4_1_stronger ha)

/-- Saving 11δ at width 5δ for all nonzero residues of size at most Y^δ. -/
theorem power_bound (hd : 0 < δ) (hu : 492800*δ ≤ rho 4/16) :
    PowerBound δ := by
  refine (Complements.Amplification.power_bound hd hu).mono ?_
  intro Y H a M N Q P hp F ξ f ha hb hm hn hq hf hu hg
  exact H ha hb hm hn hq ⟨hf.lower, hf.upper, hf.unit, hf.agree⟩ hu hg
end KloostermanRecord.Amplification

/-! ## 5.1–5.3. Incidences, subprobability measures and parallelograms -/
namespace KloostermanRecord.Rows
open Amplification
variable {C : ℝ}
/-- Distance to an integer at most w. -/ def Near (x w : ℝ) := ∃ k : ℤ, |x-k| ≤ w
/-- The mixed term for two rows based at (a,α). -/
def cross (a : ℤ) (α : ℝ) (x y : ℤ) (ζ ξ : ℝ) :=
  ((x:ℝ)-a)*(ζ-α)+((y:ℝ)-a)*(ξ-α)
/-- Many rows have a common small denominator at the stated precision. -/
def ManyRational (M Z C : ℝ) (s : Finset ℤ) (f : ℤ → ℝ) (n : ℕ) :=
  ∃ t : Finset ℤ, t ⊆ s ∧ M/(10^7*C^5*Z^5) ≤ t.card ∧
    ∃ k : ℤ, 0 < k ∧ (k:ℝ) ≤ Z^37 ∧ ∀ i ∈ t, Near (k*f i) (Z^n/M^2)
/-- Dense row incidences force simultaneous rational approximations. -/
def IncidenceBound (C : ℝ) (m n : ℕ) :=
  ∀ᶠ Z : ℝ in atTop, ∀ {M : ℝ} {a : ℤ} {α b : ℝ} {f g : ℤ → ℝ}
    {s : Finset ℤ} {A : ℤ → Finset ℤ},
    Z^m ≤ M → a ∈ dyad M → s ⊆ dyad M → (∀ i ∈ s, A i ⊆ dyad M) →
    (∀ i ∈ s, Near (i*f i-b) (C*Z/M)) →
    (∀ y ∈ s, ∀ x ∈ A y, Near (cross a α x y (f y) (g x)) (C*Z/M)) →
    M^2/(C*Z) ≤ ∑ y ∈ s, ((A y).card:ℝ) → ManyRational M Z C s f n

/-- Incidences at length Z^100 or greater. -/
theorem lemma_5_1 (hc : 1 ≤ C) : IncidenceBound C 100 87 :=
  Complements.Rows.lemma_5_1 hc

/-- Shorter rows and a smaller approximation error. -/
theorem lemma_5_1_stronger (hc : 1 ≤ C) : IncidenceBound C 49 47 :=
  Complements.Rows.lemma_5_1_stronger hc
/-- Rational approximation with denominator at most Z^37. -/
def Simple (Z W t : ℝ) :=
  ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ Z^37 ∧ Near (q*t) W
/-- A discrete subprobability measure in each row, supported near a prescribed congruence. -/
structure Law (ι : Type*) (M Z b : ℝ) where
  wt : ℤ → ι → ℝ
  arg : ℤ → ι → ℝ
  pos : ∀ i ∈ dyad M, ∀ k, 0 ≤ wt i k
  finite : ∀ i ∈ dyad M, Summable (wt i)
  mass : ∀ i ∈ dyad M, ∑' k, wt i k ≤ 1
  window : ∀ i ∈ dyad M, ∀ k, 0 < wt i k → Near (i*arg i k-b) (Z/M)
variable {ι κ τ : Type*} {M Z b : ℝ} (W : Law ι M Z b)
/-- Integral of F against the measure in row i. -/
def Law.mean (i : ℤ) (F : ℝ → ℝ) := ∑' k, W.wt i k * F (W.arg i k)
/-- Sum of the independent integrals over two rows. -/
def pairMean (X : Law ι M Z b) (Y : Law κ M Z b) (W : ℤ → ℤ → ℝ → ℝ → ℝ) :=
  ∑ x ∈ dyad M, X.mean x fun ξ => ∑ y ∈ dyad M, Y.mean y (W x y ξ)
/-- Real indicator of P. -/ def flag (P : Prop) : ℝ := if P then 1 else 0
/-- Error in the congruence at the fourth vertex. -/
def fourth (b : ℝ) (a x y : ℤ) (α ξ ζ : ℝ) :=
  (((x+y-a:ℤ):ℝ)*(ξ+ζ-α)-b)
/-- The fourth congruence holds but ζ has no such approximation. -/
def excluded (Z w W b : ℝ) (a : ℤ) (α : ℝ) (x y : ℤ) (ξ ζ : ℝ) :=
  Near (fourth b a x y α ξ ζ) w ∧ ¬ Simple Z W ζ
/-- Indicator of the exceptional event. -/
def trial (Z w W b : ℝ) (a : ℤ) (α : ℝ) (x y : ℤ) (ξ ζ : ℝ) :=
  flag (excluded Z w W b a α x y ξ ζ)
/-- Total weight of exceptional triples of labelled rows. -/
def tripleMass (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b) (W : ℝ) :=
  ∑ a ∈ dyad M, A.mean a fun α => pairMean X Y (trial Z (Z/M) W b a α)

private def mapLaw (Z' : Law ι M Z b) : Complements.Rows.Law ι M Z b :=
  ⟨Z'.wt, Z'.arg, Z'.pos, Z'.finite, Z'.mass, Z'.window⟩

/-- The original upper bound on exceptional mass. -/
theorem corollary_5_2 :
    ∀ᶠ Z : ℝ in atTop, ∀ {M b : ℝ} (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b),
      Z^100 ≤ M → tripleMass A X Y (Z^87/M^2) ≤ M^3/Z := by
  refine (Complements.Rows.corollary_5_2 (ι := ι) (κ := κ) (τ := τ)).mono ?_
  intro Z H M b A X Y hm
  exact H (mapLaw A) (mapLaw X) (mapLaw Y) hm

/-- A uniform little-o estimate with shorter rows and finer approximation. -/
theorem corollary_5_2_stronger {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {M b : ℝ} (A : Law ι M Z b) (X : Law κ M Z b) (Y : Law τ M Z b),
      Z^49 ≤ M → tripleMass A X Y (Z^47/M^2) ≤ ε*(M^3/Z) := by
  refine (Complements.Rows.corollary_5_2_stronger (ι := ι) (κ := κ) (τ := τ) he).mono ?_
  intro Z H M b A X Y hm
  exact H (mapLaw A) (mapLaw X) (mapLaw Y) hm
/-- Three row indices. -/ abbrev Trip := ℤ × ℤ × ℤ
/-- Four rows with small second difference modulo one. -/
def Para (s : Finset ℤ) (f : ℤ → ℝ) (w : ℝ) (a x y : ℤ) :=
  a ∈ s ∧ x ∈ s ∧ y ∈ s ∧ x+y-a ∈ s ∧ Near (f a + f (x+y-a) - f x - f y) w
/-- Index triples giving such a parallelogram. -/
def triples (s : Finset ℤ) (f : ℤ → ℝ) (w : ℝ) :=
  (s ×ˢ s ×ˢ s).filter fun t : Trip => Para s f w t.1 t.2.1 t.2.2
/-- Many parallelograms force a rational approximation at a vertex. -/
def ParallelogramBound (C : ℝ) (m n : ℕ) :=
  ∀ᶠ Z : ℝ in atTop, ∀ {M N b : ℝ} {s : Finset ℤ} {f : ℤ → ℝ},
    Z^m ≤ M → M ≤ N → s ⊆ dyad M → (∀ i ∈ s, Near (i*f i-b) (Z/N)) →
    M^3/(C*Z) ≤ ((triples s f (Z/(M*N))).card:ℝ) →
    ∃ a ∈ s, Simple Z (Z^n/(M*N)) (f a)

/-- The parallelogram criterion of the first edition. -/
theorem corollary_5_3 (hc : 1 ≤ C) : ParallelogramBound C 170 43 :=
  Complements.Rows.corollary_5_3 hc

/-- Halving the required exponent of the row length. -/
theorem corollary_5_3_stronger (hc : 1 ≤ C) : ParallelogramBound C 85 41 :=
  Complements.Rows.corollary_5_3_stronger hc
end KloostermanRecord.Rows

/-! ## 6.1. Separating slopes on a product of cyclic groups -/
namespace KloostermanRecord.Shifts
open Cubes
variable {K ι κ τ σ I : Type*} [AddCommGroup K] [Fintype K] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype I]
variable {h p T R : ℕ} [NeZero h] [NeZero p] [NeZero R]
/-- Pointwise bound by one. -/ def UnitBound (V : K → ℂ) := ∀ z, ‖V z‖ ≤ 1
/-- Difference of two sampled shifts. -/ def step (A : ι → K) (s : ι × ι) := A s.2 - A s.1
/-- Multiplicative derivative. -/ abbrev diff (V : K → ℂ) (h : K) := multiplicativeDerivative V h
/-- One direction of differencing, averaged over the point and the shifts. -/
def oneBox (X : ι → K) (V : K → ℂ) : ℝ :=
  𝔼 s, (𝔼 z, diff V (step X s) z).re
/-- Two independent directions. -/
def two (X : ι → K) (Y : κ → K) (V : K → ℂ) : ℝ :=
  𝔼 t, oneBox X (diff V (step Y t))
/-- Three independent directions. -/
def three (X : ι → K) (Y : κ → K) (Z : τ → K) (V : K → ℂ) : ℝ :=
  𝔼 u, two X Y (diff V (step Z u))
/-- Two directions using the same sample index. -/
def shared (X : I → ι → K) (A : I → κ → K) (V : K → ℂ) :=
  𝔼 i, two (X i) (A i) V
/-- Three directions using independent sample indices. -/
def independent (X : I → ι → K) (V : K → ℂ) :=
  𝔼 k, 𝔼 i, 𝔼 j, three (X i) (X j) (X k) V
/-- Translate times conjugate. -/ def deltaPlus (V : K → ℂ) (h : K) (z : K) := V (z+h)*star (V z)
/-- One-based index. -/ def index (i : Fin T) : ℤ := (i.val:ℤ) + 1
/-- Product of two cyclic groups. -/ abbrev Cylinder (h p : ℕ) := ZMod h × ZMod p
/-- Shift in a sampled direction with intercept θ in the slope parameter. -/
def slope (h T : ℕ) (θ : ZMod p) (i : Fin R) (t : Fin T) : Cylinder h p :=
  ((index t:ZMod h),-(θ+(index i:ZMod p))*(index t:ZMod p))
/-- Vertical multiplicative derivative. -/
def shifted (V : Cylinder h p → ℂ) (y : ℤ) := deltaPlus V (0,(y:ZMod p))
/-- Mean box product for a paired choice of slopes. -/
def bTwo (T R : ℕ) (θ θ' : ZMod p) (V : Cylinder h p → ℂ) :=
  shared (slope (R := R) h T θ') (slope h T θ) V
/-- Mean box product for independent slopes after a vertical derivative. -/
def hMean (T R : ℕ) (θ : ZMod p) (V : Cylinder h p → ℂ) (U : ℝ) :=
  𝔼 y ∈ Plane.axis U, independent (slope (R := R) h T θ) (shifted V y)

/-- Separation with the original vertical window. -/
theorem lemma_6_1 {M : ℝ} (hm : 800 ≤ M) (hr : R ≤ ⌊M/400⌋₊)
    (θ θ' : ZMod p) {V : Cylinder h p → ℂ} (hv : UnitBound V) :
    bTwo ⌊M/400⌋₊ R θ θ' V^64 ≤
      1/(R:ℝ)^2 + 12219*√(hMean ⌊M/400⌋₊ R θ' V (8*M*R)) :=
  Complements.Shifts.lemma_6_1 hm hr θ θ' hv

/-- Separation over the shorter window of radius 2RT. -/
theorem short_window [NeZero T] (θ θ' : ZMod p) {V : Cylinder h p → ℂ}
    (hv : UnitBound V) (hr : R ≤ T) :
    bTwo T R θ θ' V^64 ≤ 1/(R:ℝ)^2 + 216*√(hMean T R θ' V (2*R*T)) :=
  Complements.Shifts.short_window θ θ' hv hr
end KloostermanRecord.Shifts

/-! ## 7.1. Row frequencies and their concentration near rational points -/
namespace KloostermanRecord.Spectrum
open Shifts Rows Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C D : ℝ} {V : Cylinder h p → ℂ}
variable {R T : ℕ} [NeZero R] [NeZero T]
/-- Standard additive character of frequency ξ. -/ def wave (ξ x : ZMod p) : ℂ := ZMod.stdAddChar (x*ξ)
/-- Normalized Fourier coefficient. -/ def ft (V : ZMod p → ℂ) (ξ : ZMod p) := 𝔼 x, V x * star (wave ξ x)
/-- Least residue divided by p. -/ def frac (ξ : ZMod p) := (ξ.val:ℝ)/p
/-- Fourier coefficient along row m. -/
def row (V : Cylinder h p → ℂ) (m : ZMod h) (ξ : ZMod p) :=
  ft (fun x => V (m,x)) ξ
/-- Least nonnegative row index. -/ def height (m : ZMod h) : ℤ := m.val
/-- Fourier energy at one frequency. -/ def wt (V : Cylinder h p → ℂ) (m : ZMod h) (ξ : ZMod p) := ‖row V m ξ‖^2
/-- Congruence arc selected by the row index m. -/
def window (N S : ℝ) (m : ℤ) (ξ : ZMod p) :=
  Near (m*frac ξ) (4*S/N)
/-- Frequency near a rational with denominator at most Q. -/
def regularArc (M N S Q : ℝ) (ζ : ZMod p) :=
  ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ Q ∧ Near (q*frac ζ) (4*q*S/(M*N))
/-- Row energy on the union of the rational arcs. -/
def single (M N S Q : ℝ) (V : Cylinder h p → ℂ) (y : ℤ) :=
  ∑ ζ, wt V y ζ * flag (regularArc M N S Q ζ)
/-- Mean rational-arc energy over the dyadic rows. -/
def arcEnergy (M N S Q : ℝ) (V : Cylinder h p → ℂ) :=
  𝔼 y ∈ dyad M, single M N S Q V y
/-- The row spectra lie in their prescribed windows. -/
def Localized (M N S : ℝ) (V : Cylinder h p → ℂ) :=
  ∀ m ξ, row V m ξ ≠ 0 → height m ∈ dyad M ∧ window N S (height m) ξ
/-- Basic size conditions for the two scales and the cyclic group. -/
structure Resolution (p : ℕ) (M N S C : ℝ) : Prop where
  mp : 0 < M
  np : 0 < N
  scale : 1 ≤ S
  constant : 1 ≤ C
  grid : (p:ℝ) ≤ C*M*N
/-- Spacing, sample lengths and relative sizes for the tetrahedron estimate. -/
structure Scales (h p R T : ℕ) (M N S C D : ℝ) : Prop
    extends Resolution p M N S C where
  lower : M*N ≤ C*p
  mn : M ≤ N
  rows : 4*M < h
  tLower : M ≤ 800*T
  tUpper : T ≤ h
  rLower : M ≤ 2*S^3*R
  big : 10^10 ≤ D
  sd : S ≤ D
  cd : C ≤ D
  length : D^1568 ≤ M
/-- Geometric counting constant. -/ def chargeCost (C : ℝ) := 216*2048^3*(144*2048*C)^3*100000
/-- Overall tetrahedron constant. -/ def tetraCost (C : ℝ) := 46*chargeCost C + 151007233

omit [NeZero h] [NeZero p] [NeZero R] [NeZero T] in
private theorem mapScales (u : Scales h p R T M N S C D) :
    Complements.Spectrum.Scales h p R T M N S C D :=
  ⟨⟨u.mp, u.np, u.scale, u.constant, u.grid⟩, u.lower, u.mn, u.rows, u.tLower, u.tUpper,
    u.rLower, u.big, u.sd, u.cd, u.length⟩

/-- Bound with the original fourth power of S. -/
theorem proposition_7_1 (hs : Scales h p R T M N S C D)
    (hl : Localized M N S V) (hu : UnitBound V) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := R) h T θ) V ≤
      tetraCost C * (1/D + D^14 * S^4 * √(1/D^32+arcEnergy M N S (D^1185) V)) := by
  exact Complements.Spectrum.proposition_7_1 (mapScales hs) hl hu θ

/-- Third power of S and a variable exponent for the denominator cutoff. -/
theorem power_version (hs : Scales h p R T M N S C D)
    {j : ℕ} (hj : 12 ≤ j) (hj' : j ≤ 32)
    (hl : Localized M N S V) (hu : UnitBound V) (θ : ZMod p) :
    Shifts.independent (Shifts.slope (R := R) h T θ) V ≤
      tetraCost C * (1/D + D^14 * S^3 * √(1/D^j+arcEnergy M N S (D^(1+37*j)) V)) := by
  exact Complements.Spectrum.power_version (mapScales hs) hj hj' hl hu θ
end KloostermanRecord.Spectrum

/-! ## 8.1 and 1.3. Moving frequency windows and three distinct slopes -/
namespace KloostermanRecord.Weights
/-- Common bound for logarithms, divisor counts and numbers supported on one set of prime factors. -/
structure Scale (X L : ℝ) : Prop where
  base : 2 ≤ X
  large : 2^20 ≤ L
  log : Real.log X ≤ L
  tau : ∀ {a : ℕ}, (a : ℝ) ≤ X^256 → (a.divisors.card : ℝ) ≤ L
  smooth : ∀ {i : ℕ}, i ≠ 0 → (i : ℝ) ≤ X → ∀ s : Finset ℕ,
    (∀ j ∈ s, 0 < j ∧ (j : ℝ) ≤ X ∧ j.primeFactors ⊆ i.primeFactors) →
      (s.card : ℝ) ≤ L
end KloostermanRecord.Weights

namespace KloostermanRecord.Products
open Spectrum Shifts Rows Cubes Amplification
variable {p : ℕ} [NeZero p] {M N S C B D Z Q : ℝ} {g : ZMod p → ℂ} {ℓ : ZMod p} {γ c : ℝ}
/-- Size of the prime modulus relative to the product and an arithmetic loss bound. -/
structure Modulus (p : ℕ) (M N C S : ℝ) : Prop where
  hm : 2 ≤ M
  mn : M ≤ N
  hc : 1 ≤ C
  lower : M*N ≤ C*p
  upper : (p:ℝ) ≤ C*M*N
  scale : Weights.Scale (M*N) S
/-- Size conditions for the finite moving-window estimate. -/
structure Growth (p : ℕ) (M N S C D B Q : ℝ) : Prop
    extends Modulus p M N C S where
  many : 10*C ≤ S
  big : 10^10 ≤ S
  d : S^512 ≤ D
  q : 1 ≤ Q
  b : S^4 ≤ B
  long : D^1568 ≤ M
  room : Q*B^340 ≤ M
/-- Fourth-power U² threshold. -/
def flat (g : ZMod p → ℂ) (B Q : ℝ) :=
  Q^2*B^313*gowersNorm 2 g ^ 4 ≤ 1
/-- Multiplicative derivative at the shift θm. -/
def derivative (g : ZMod p → ℂ) (θ : ZMod p) (m : ℤ) := deltaPlus g (θ*(m:ZMod p))
/-- Arc cut out by multiplication by q. -/
def disk (p : ℕ) [NeZero p] (r b : ℝ) (q : ℤ) :=
  univ.filter (fun ξ : ZMod p => Near (q*frac ξ-b) r)
/-- Fourier energy on that arc. -/
def portion (V : ZMod p → ℂ) (r b : ℝ) (q : ℤ) :=
  ∑ ξ ∈ disk p r b q, ‖ft V ξ‖^2
/-- Mean energy of derivatives tested on the moving arcs. -/
def rowShare (M N S b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) :=
  𝔼 m ∈ dyad M, portion (derivative g θ m) (S/N) b m
/-- Moving-window energy averaged over shifts and rows. -/
def moving (M N S : ℝ) (g : ZMod p → ℂ) (ℓ : ZMod p) (b : ℤ → ℝ) :=
  𝔼 i ∈ Plane.axis (2*N), rowShare M N S (b i) g (ℓ*i)
/-- Mean energy constant. -/ def energyCost (C : ℝ) := tetraCost C * (1+√(1+100000000*C^4))
/-- Moving-window constant. -/ def spreadCost (C : ℝ) := 264*(1+216*√(energyCost C))

omit [NeZero p] in
private theorem mapModulus (u : Modulus p M N C S) :
    Complements.Products.Modulus p M N C S :=
  ⟨u.hm, u.mn, u.hc, u.lower, u.upper,
    ⟨u.scale.base, u.scale.large, u.scale.log, u.scale.tau, u.scale.smooth⟩⟩

omit [NeZero p] in
private theorem mapGrowth (w : Growth p M N S C D B Q) :
    Complements.Products.Growth p M N S C D B Q :=
  ⟨mapModulus w.toModulus, w.many, w.big, w.d, w.q, w.b, w.long, w.room⟩

/-- Moving-window bound at the specified U² threshold. -/
theorem lemma_8_1 [Fact p.Prime] (hp : Modulus p M N C S)
    (hs : 10^10 ≤ S) (hc : 10*C ≤ S) (hm : S^5794174 ≤ M)
    (hℓ : ℓ ≠ 0) (hg : UnitBound g) (hf : gowersNorm 2 g ≤ 1/S^1487073) (b : ℤ → ℝ) :
    moving M N S g ℓ b ≤ spreadCost C/S := by
  exact Complements.Products.lemma_8_1 (mapModulus hp) hs hc hm hℓ hg hf b

/-- The bound with separate size and approximation parameters. -/
theorem finite_window [Fact p.Prime] (w : Growth p M N S C D B Q)
    (hz : D^12 ≤ Z) (hz' : Z ≤ D^32) (hq : D*Z^37 ≤ Q)
    (hzl : D^30*S^6 ≤ Z) (hb : D^30*S^8 ≤ B)
    (hℓ : ℓ ≠ 0) (hg : UnitBound g) (hf : flat g B Q) (b : ℤ → ℝ) :
    moving M N S g ℓ b ≤ spreadCost C/S := by
  exact Complements.Products.finite_window (mapGrowth w) hz hz' hq hzl hb hℓ hg hf b
/-- Mean of three translates at the given slopes. -/
def triple (F G H : ZMod p → ℂ) (u v w : ZMod p) (m n : ℤ) :=
  𝔼 x, F (x+u*m*n) * G (x+v*m*n) * H (x+w*m*n)
/-- Weighted dyadic sum of the three translates divided by MN. -/
def bilinear (M N : ℝ) (A B : ℤ → ℂ) (F G H : ZMod p → ℂ) (u v w : ZMod p) :=
  (∑ m ∈ dyad M, ∑ n ∈ dyad N, A m * B n * triple F G H u v w m n) / ((M:ℂ)*N)
/-- Fourth-moment constant. -/ def fourthCost (C : ℝ) : ℝ := 24*(1/2+2*spreadCost C)
/-- Three-slope constant. -/ def bilinearCost (C : ℝ) : ℝ := 4 * (1 + fourthCost C)
/-- Bilinear saving from small U² norm of any of the three functions. -/
def ThreeSlopeBound (γ c C δ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {M N : ℝ} {p : ℕ} [Fact p.Prime] {u v w : ZMod p}
    {A B : ℤ → ℂ} {F G H : ZMod p → ℂ},
    M*N = X → X^γ ≤ M → M ≤ N → X ≤ C*p → (p:ℝ) ≤ C*X →
    u ≠ v → v ≠ w → w ≠ u →
    (∀ i ∈ dyad M, ‖A i‖ ≤ 1) → (∀ j ∈ dyad N, ‖B j‖ ≤ 1) →
    UnitBound F → UnitBound G → UnitBound H →
    min (gowersNorm 2 F) (min (gowersNorm 2 G) (gowersNorm 2 H)) ≤ X^(-c) →
    ‖bilinear M N A B F G H u v w‖ ≤ bilinearCost C * X^(-δ)

/-- The original range and saving. -/
theorem theorem_1_3 (hC : 1 ≤ C) (hc : 0 < c) (hg : c ≤ γ/8) :
    ThreeSlopeBound γ c C (c/2000000/8) :=
  Complements.Products.theorem_1_3 hC hc hg

/-- Up to c = γ/4 with saving c/5948292. -/
theorem strong_bilinear (hC : 1 ≤ C) (hc : 0 < c) (hg : 4*c ≤ γ) :
    ThreeSlopeBound γ c C (c/5948292) :=
  Complements.Products.strong_bilinear hC hc hg
end KloostermanRecord.Products

/-! ## A.1. Mellin expansions and arbitrary measurable restrictions to high frequencies -/
namespace KloostermanRecord.Peaks
variable {p : ℕ} [NeZero p]
/-- Total variation on the cycle. -/ def jump (F : ZMod p → ℂ) := ∑ x, ‖F (x+1)-F x‖
/-- Bounded weight supported in the first half, with variation at most K. -/
structure Short (K : ℝ) (F : ZMod p → ℂ) : Prop where
  unit : Shifts.UnitBound F
  support : ∀ x, F x ≠ 0 → 2*x.val < p
  variation : jump F ≤ K
end KloostermanRecord.Peaks

namespace KloostermanRecord.Mellin
open Peaks MeasureTheory Cubes
variable {p : ℕ} [NeZero p] {A K : ℝ} {d R : ℕ} {Z T Q : ℝ} {ι : Type*}
/-- A short weight supported away from zero. -/
structure Interior (A K : ℝ) (V : ZMod p → ℂ) : Prop extends Short K V where
  scale : 1 ≤ A
  left : ∀ z, V z ≠ 0 → p / A ≤ z.val
/-- Nonzero terms occur before p/8. -/ def Front (V : ZMod p → ℂ) := ∀ z, V z ≠ 0 → 8*z.val < p
/-- Multiply by exp(2πit log z). -/
def twist (t : ℝ) (V : ZMod p → ℂ) (z : ZMod p) :=
  V z * additive (t*log z.val)
/-- Twisted weight on multiples of l times a character of the quotient. -/
def piece (l : ℕ) (χ : DirichletCharacter ℂ d) (V : ZMod p → ℂ) (t : ℝ) (z : ZMod p) :=
  if l ∣ z.val then twist t V z * χ ((z.val/l:ℕ):ZMod d) else 0
/-- Sum of the first R pieces. -/
def total (R : ℕ) (W : ℕ → ZMod p → ℂ) (z : ZMod p) :=
  ∑ l ∈ Icc 1 R, W l z
/-- Conductor or absolute real frequency at least Z. -/ def large (Z : ℝ) (d : ℕ) (t : ℝ) := Z ≤ d ∨ Z ≤ |t|
/-- A primitive Dirichlet character with its positive modulus. -/
structure Frequency where
  modulus : ℕ
  positive : NeZero modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive
/-- One term for this character and real frequency t. -/
def Frequency.term (r : Frequency) (l : ℕ) (V : ZMod p → ℂ) (t : ℝ) : ZMod p → ℂ :=
  let _ := r.positive
  piece l r.character V t
/-- Real frequency interval. -/ def window (T : ℝ) := Set.Icc (-T) T
/-- Size constraints and bounds for logarithms and divisor counts. -/
structure Budget (p R : ℕ) (A K Q T : ℝ) : Prop where
  range : 1 ≤ R
  scale : 1 ≤ A
  jump : 0 ≤ K
  param : 1 ≤ T
  size : 8*R ≤ p
  room : 2*(R:ℝ)^2*T^2 ≤ p
  step : 8*(R:ℝ)*T*A^3 < (p:ℝ)
  norm : 1 ≤ Q
  start : A ≤ Q
  weight : K ≤ Q
  logs : 1 + log p ≤ Q
  divisors : ∀ i ∈ Icc 1 p, ((Nat.divisors i).card:ℝ) ≤ Q
/-- Weighted character integrals with a conductor cutoff and a bound on total mass per l. -/
structure Expansion (p R : ℕ) [NeZero p] (A K Q T : ℝ) (ι : Type*) where
  weight : ZMod p → ℂ
  inner : Interior A K weight
  front : Front weight
  indices : ℕ → Finset ι
  label : ℕ → ι → Frequency
  coeff : ℕ → ι → ℝ → ℂ
  conductors : ∀ l ∈ Icc 1 R, ∀ i ∈ indices l, l*(label l i).modulus ≤ R
  integrable : ∀ l ∈ Icc 1 R, ∀ i ∈ indices l,
    IntegrableOn (coeff l i) (window T) volume
  mass : ∀ l ∈ Icc 1 R,
    (∑ i ∈ indices l, ∫ t in window T, ‖coeff l i t‖) ≤ Q
variable (e : Expansion p R A K Q T ι)
/-- Integral over the selected frequencies at l. -/
def Expansion.component (s : ℕ → ι → Set ℝ) (l : ℕ) (z : ZMod p) :=
  ∑ i ∈ e.indices l, ∫ t in s l i, e.coeff l i t * (e.label l i).term l e.weight t z
/-- The sum of the selected integrals. -/
def Expansion.part (s : ℕ → ι → Set ℝ) :=
  total R (e.component s)
/-- Measurable restrictions satisfying P inside the original frequency window. -/
structure Selection (P : ℕ → ℝ → Prop) (s : ℕ → ι → Set ℝ) : Prop where
  measurable : ∀ l ∈ Icc 1 R, ∀ i ∈ e.indices l, MeasurableSet (s l i)
  subset : ∀ l ∈ Icc 1 R, ∀ i ∈ e.indices l, s l i ⊆ window T
  condition : ∀ l ∈ Icc 1 R, ∀ i ∈ e.indices l, ∀ t ∈ s l i, P (e.label l i).modulus t
variable {e} {s : ℕ → ι → Set ℝ}

private def mapFrequency (r : Frequency) : Complements.Mellin.Frequency :=
  ⟨r.modulus, r.positive, r.character, r.primitive⟩

private def mapExpansion (u : Expansion p R A K Q T ι) : Complements.Mellin.Expansion p R A K Q T ι :=
  ⟨u.weight, ⟨⟨u.inner.unit, u.inner.support, u.inner.variation⟩, u.inner.scale, u.inner.left⟩,
    u.front, u.indices, fun l i => mapFrequency (u.label l i), u.coeff,
    u.conductors, u.integrable, u.mass⟩

private theorem mapSelection (h : Selection e (large Z) s) :
    Complements.Mellin.Selection (mapExpansion e) (Complements.Mellin.large Z) s :=
  ⟨h.measurable, h.subset, h.condition⟩

private theorem part_eq : e.part s = (mapExpansion e).part s := rfl

private theorem norm_eq :
    gowersNorm 3 (e.part s) = Sampling.Cubes.gowersNorm 3 ((mapExpansion e).part s) := by
  rw [part_eq]
  rfl

omit [NeZero p] in
private theorem mapBudget (b : Budget p R A K Q T) : Complements.Mellin.Budget p R A K Q T :=
  ⟨b.range, b.scale, b.jump, b.param, b.size, b.room, b.step, b.norm,
    b.start, b.weight, b.logs, b.divisors⟩

/-- Uniform U³ decay with exponent 1/128, also giving the published exponent. -/
theorem lemma_A_1_eventual {ε θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/100)
    (he : 12*θ < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [NeZero p] {A K Z : ℝ}
      {e : Expansion p ⌊X^(1/600:ℝ)⌋₊ A K (X^θ) (X^(1/300:ℝ)) ι} {s : ℕ → ι → Set ℝ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → A ≤ X^θ → K ≤ X^θ →
      1 ≤ Z → Z ≤ X^(1/300:ℝ) → Selection e (large Z) s →
      gowersNorm 3 (e.part s) ≤ X^ε * Z^(-(1/128):ℝ) ∧
      gowersNorm 3 (e.part s) ≤ X^ε * Z^(-(1/75264):ℝ) := by
  refine (Complements.Mellin.lemma_thirteen_eventual (ι := ι) hθ hθ' he).mono ?_
  intro X H p hp A K Z u s hlo hhi hA hK hz hZ h
  rw [norm_eq]
  exact H hlo hhi hA hK hz hZ (mapSelection h)

/-- Finite bound at the original exponent with explicit coefficient mass. -/
theorem lemma_A_1 (b : Budget p R A K Q T) (hz : 1 ≤ Z) (hZ : Z ≤ T)
    (h : Selection e (large Z) s) :
    gowersNorm 3 (e.part s) ≤ 2*Q^3*Z^(-(1/75264):ℝ) := by
  rw [norm_eq]
  exact Complements.Mellin.lemma_thirteen (mapBudget b) hz hZ (mapSelection h)
end KloostermanRecord.Mellin

/-! ## 9.1. Smooth model of a multiplicative convolution and uniform errors on intervals -/
namespace KloostermanRecord.Weights
/-- Reduced residues. -/ def units (d : ℕ) := (range d).filter fun v => v.Coprime d
/-- Standard additive character for positive q. -/
def ch (q : ℕ) (u : ZMod q) : ℂ := if h : q = 0 then 1 else @ZMod.stdAddChar q ⟨h⟩ u
end KloostermanRecord.Weights

namespace KloostermanRecord.Arc
variable {q : ℕ}
/-- Multiplicity in a cyclic interval of length l starting at z. -/
def count (z : ZMod q) (l : ℕ) (x : ZMod q) : ℂ :=
  ∑ j ∈ range l, if z + (j:ZMod q) = x then 1 else 0
/-- Logarithmic interval cost. -/ def fee (q : ℕ) := 1 + 2 * (1 + log q)
end KloostermanRecord.Arc

namespace KloostermanRecord.Insertion
open Amplification
/-- Multiplicative convolution of two weighted dyads reduced modulo p. -/
def convolution (p : ℕ) (M N : ℝ) (a b : ℤ → ℂ) (x : ZMod p) :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, if (m:ZMod p)*n = x then a m*b n else 0
end KloostermanRecord.Insertion

namespace KloostermanRecord.Model
open Amplification Mellin MeasureTheory Weights
variable {ι : Type*}
/-- Finite weighted sequence of integer locations. -/
structure Series (ι : Type*) where
  support : Finset ι
  place : ι → ℕ
  amount : ι → ℂ
/-- Weighted pair products indexed by the two integer variables. -/
def input (U V : ℝ) (a b : ℤ → ℂ) : Series (ℤ × ℤ) where
  support := dyad U ×ˢ dyad V
  place u := u.1.toNat*u.2.toNat
  amount u := a u.1 * b u.2
/-- Ramanujan sum at z−w. -/
def ramanujan (q z w : ℕ) : ℂ :=
  ∑ i ∈ Weights.units q,
    ch q ((z*i:ℕ):ZMod q) * conj (ch q ((w*i:ℕ):ZMod q))
/-- Sum of Ramanujan sums through R. -/ def kernel (R z w : ℕ) := ∑ q ∈ Icc 1 R, ramanujan q z w
/-- Rescaled Fourier integral. -/
def arch (T : ℝ) (W : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t in window T, W (t/T) * additive (t*u)
/-- Truncated Ramanujan and real Fourier model with spatial cutoff Ψ. -/
def smooth (S : Series ι) (R : ℕ) (X T : ℝ) (W Ψ : ℝ → ℂ) (z : ℕ) :=
  Ψ (z/X) * ∑ i ∈ S.support, S.amount i / (S.place i:ℂ) * kernel R z (S.place i) *
    arch T W (log z - log (S.place i))
/-- Arithmetic cutoff. -/ def index (X : ℝ) := ⌊X^(1/600:ℝ)⌋₊
/-- Real frequency cutoff. -/ def height (X : ℝ) := X^(1/300:ℝ)
/-- Smooth model of the pair products at the standard cutoffs. -/
def standard (X U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  smooth (input U V a b) (index X) X (height X) W Ψ
/-- Model evaluated on least nonnegative residues. -/
def standardCycle (p : ℕ) (X U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) (z : ZMod p) :=
  standard X U V a b W Ψ z.val
/-- Pointwise loss exponent. -/ def tiny : ℝ := 1/10^13
/-- Cubic saving. -/ def gain : ℝ := 8/10^12
/-- Original cubic saving. -/ def wanted : ℝ := 3/10^12
end KloostermanRecord.Model

namespace KloostermanRecord.FourierModel
open Model Spectrum Amplification Insertion Cubes Arc
variable {p : ℕ} [NeZero p] {ε θ : ℝ} {W Ψ : ℝ → ℂ}
/-- Smooth frequency cutoff and continuously differentiable spatial cutoff. -/
structure Tests (W Ψ : ℝ → ℂ) : Prop where
  compact : HasCompactSupport W
  smooth : ContDiff ℝ (⊤ : ℕ∞) W
  center : W 0 = 1
  support : ∀ t, W t ≠ 0 → |t| ≤ 1
  compact_cut : HasCompactSupport Ψ
  smooth_cut : ContDiff ℝ 1 Ψ
  range : ∀ t, Ψ t ≠ 0 → t ∈ Set.Icc (1/2:ℝ) 5
  plateau : ∀ t ∈ Set.Icc (1:ℝ) 4, Ψ t = 1
/-- Unnormalized transform at a real frequency. -/
def circle (F : ZMod p → ℂ) (ξ : ℝ) :=
  ∑ x, F x * additive (-ξ*x.val)
/-- Full and interval bounds at real frequencies and a normalized cyclic bound. -/
def FourierBounds (F : ZMod p → ℂ) (X ε : ℝ) : Prop :=
  (∀ ξ, ‖circle F ξ‖ ≤ X^(1+(ε-(1/600:ℝ)/2))) ∧
  (∀ z l, l ≤ p → ∀ ξ, ‖circle (fun x => count z l x * F x) ξ‖ ≤ X^(1+(ε-(1/600:ℝ)/2))) ∧
  (∀ y, ‖ft F y‖ ≤ X^(ε-(1/600:ℝ)/2))
/-- Cyclic convolution minus its smooth model. -/
def errorCycle (p : ℕ) [NeZero p] (X U V : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) :=
  convolution p U V a b - standardCycle p X U V a b W Ψ
/-- Uniform pointwise, Fourier and U³ bounds, including restrictions to cyclic intervals. -/
structure Estimates (p : ℕ) [NeZero p] (X U V ε : ℝ) (a b : ℤ → ℂ) (W Ψ : ℝ → ℂ) : Prop where
  point : ∀ n : ℕ, ‖standard X U V a b W Ψ n‖ ≤ X^ε
  circle : FourierBounds (errorCycle p X U V a b W Ψ) X ε
  residual : ∀ z, ‖errorCycle p X U V a b W Ψ z‖ ≤ X^Model.tiny
  cubic : gowersNorm 3 (errorCycle p X U V a b W Ψ) ≤ X^(-Model.gain)
  published : gowersNorm 3 (errorCycle p X U V a b W Ψ) ≤ X^(-Model.wanted)
  interval : ∀ z l, l ≤ p → gowersNorm 3
    (fun x => count z l x * errorCycle p X U V a b W Ψ x) ≤ Arc.fee p * X^(-Model.gain)

private theorem mapTests (h : Tests W Ψ) : Complements.FourierModel.Tests W Ψ :=
  ⟨h.compact, h.smooth, h.center, h.support, h.compact_cut, h.smooth_cut, h.range, h.plateau⟩

private theorem mapEstimates {X U V : ℝ} {a b : ℤ → ℂ}
    (h : Complements.FourierModel.Estimates p X U V ε a b W Ψ) :
    Estimates p X U V ε a b W Ψ :=
  ⟨h.point, h.circle, h.residual, h.cubic, h.published, h.interval⟩

/-- Smooth approximation including the original saving on every cyclic interval. -/
theorem proposition_9_1 (h : Tests W Ψ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^δ) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^δ) →
      Estimates p X U V ε a b W Ψ ∧
      ∀ z l, l ≤ p → gowersNorm 3
        (fun x => count z l x * errorCycle p X U V a b W Ψ x) ≤ X^(-Model.wanted) := by
  obtain ⟨δ,hδ,H⟩ := Complements.FourierModel.proposition_9_1 (mapTests h) he
  refine ⟨δ,hδ,H.mono ?_⟩
  intro X hX p hp U V a b hlo hhi hUV hU hV ha hb
  obtain ⟨hfull,hint⟩ := hX hlo hhi hUV hU hV ha hb
  exact ⟨mapEstimates hfull, hint⟩

/-- Explicit coefficient range and strengthened cubic estimate. -/
theorem approximation (h : Tests W Ψ) (hθ : 0 < θ) (ht : 12*θ < Model.tiny) (he : θ ≤ ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {p : ℕ} [Fact p.Prime] {U V : ℝ} {a b : ℤ → ℂ},
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → U*V = X → X^(1/5:ℝ) ≤ U → X^(1/5:ℝ) ≤ V →
      (∀ i ∈ dyad U, ‖a i‖ ≤ X^(θ/8)) → (∀ j ∈ dyad V, ‖b j‖ ≤ X^(θ/8)) →
      Estimates p X U V ε a b W Ψ := by
  refine (Complements.FourierModel.approximation (mapTests h) hθ ht he).mono ?_
  intro X hX p hp U V a b hlo hhi hUV hU hV ha hb
  exact mapEstimates (hX hlo hhi hUV hU hV ha hb)
end KloostermanRecord.FourierModel

/-! ## 11.1 and 11.2. Three input sequences with one short factorization -/
namespace KloostermanRecord.Characters
/-- Complex Dirichlet characters. -/ abbrev DC (q : ℕ) := DirichletCharacter ℂ q
end KloostermanRecord.Characters

namespace KloostermanRecord.Weights
/-- Natural numbers in (X,2X]. -/ def box (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊
/-- A subinterval of the dyad. -/
structure Segment (N : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ box N
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I
/-- Class indicator minus the coprime average. -/
def delta (q c t : ℕ) : ℂ :=
  (if (t:ZMod q) = c then 1 else 0) - (if t.Coprime q then (q.totient:ℂ)⁻¹ else 0)
end KloostermanRecord.Weights

namespace KloostermanRecord.Weights.Conduct
open Characters
variable {q : ℕ}
/-- Character kernel at c and n. -/ def zeta (c n : ℕ) (χ : DC q) := conj (χ c) * χ n
/-- Class indicator with all characters of conductor at most F subtracted. -/
def chiDelta (F : ℝ) (q c t : ℕ) : ℂ :=
  letI : Fintype (DC q) := @DirichletCharacter.fintype ℂ Complex.commRing Field.isDomain q
  (if (t:ZMod q) = c then 1 else 0) -
    (q.totient:ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor:ℝ) ≤ F, zeta c t χ
end KloostermanRecord.Weights.Conduct

namespace KloostermanRecord.Central
open Amplification Weights Weights.Conduct
variable {C : ℝ} {a : ℤ}
/-- The exponent 10⁻¹⁷. -/ def base : ℝ := 1/10^17
/-- Enlarged width. -/ def skew : ℝ := 7*base
/-- Absolute saving. -/ def saving : ℝ := 15*base
/-- Residue growth exponent. -/ def step : ℝ := 3*base/2
/-- Conductor cutoff. -/ def bottom (M : ℝ) := M^(1/6000:ℝ)
/-- Original range up to a constant C. -/
def Centered (C Y x : ℝ) :=
  Y^(1-12*base/5) ≤ C*x ∧ x ≤ C*Y^(1+12*base/5)
/-- Factorization with both factors at least M^(1/5). -/
def Short (M U V : ℝ) : Prop :=
  U*V = M ∧ M^(1/5:ℝ) ≤ U ∧ M^(1/5:ℝ) ≤ V
/-- Number of positive divisors. -/ def tau (q : ℕ) := (q.divisors.card:ℝ)
/-- A divisor power bound on the dyad. -/
def Mild (C : ℝ) (k : ℕ) (U : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ i ∈ box U, ‖u i‖ ≤ C*tau i^k
/-- Moduli in the dyad coprime to a. -/
def moduli (a : ℤ) (Q : ℝ) := (box Q).filter fun q : ℕ => IsCoprime (q:ℤ) a
/-- Least nonnegative representative. -/ def target (a : ℤ) (q : ℕ) := (a:ZMod q).val
/-- Total absolute discrepancy for three weights after removing low conductors. -/
def triple (a : ℤ) (W Q U V N : ℝ) (u v G : ℕ → ℂ) :=
  ∑ q ∈ moduli a Q, ‖∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    u i * v j * chiDelta W q (target a q) (i*j*n)‖

/-- Central estimate in the original range. -/
theorem theorem_11_1 (ha : a ≠ 0) (hC : 1 ≤ C) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      Centered C Y M → Centered C Y N → Centered C Y Q → Short M U V →
      Mild C k U u → Mild C k V v → Mild C k N G →
      triple a (bottom M) Q U V N u v G ≤ Y^(2-base) :=
  Complements.Central.theorem_11_1 ha hC k

/-- Absolute and relative savings with three independent scales and a growing residue. -/
theorem theorem_11_1_stronger (hC : 1 ≤ C) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      a ≠ 0 → |(a:ℝ)| ≤ Y^step → inRange Y skew M → inRange Y skew N →
      inRange Y skew Q → Short M U V → Mild C k U u → Mild C k V v → Mild C k N G →
      triple a (bottom M) Q U V N u v G ≤ Y^(2-saving) ∧
      triple a (bottom M) Q U V N u v G ≤ M*N*Y^(-base) :=
  Complements.Central.theorem_11_1_stronger hC k
/-- Total absolute discrepancy with the coprime average subtracted. -/
def ordinary (a : ℤ) (Q U V N : ℝ) (u v G : ℕ → ℂ) :=
  ∑ q ∈ moduli a Q, ‖∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    u i * v j * Weights.delta q (target a q) (i*j*n)‖
/-- Uniform progression bound on every subinterval with an extra coprimality condition. -/
def Bias (U : ℝ) (B : ℕ) (E : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ I : Finset ℕ, Segment U I → ∀ r : ℕ, 0 < r → ∀ d : ℕ, 0 < d → ∀ c : ℕ,
    c.Coprime d → ‖∑ i ∈ I with i.Coprime r, u i * Weights.delta d c i‖ ≤ U * tau r^B * E
/-- At least one of the three weights has the stated Siegel–Walfisz accuracy. -/
def OnOne (U V N : ℝ) (u v G : ℕ → ℂ) (B j : ℕ) (C : ℝ) :=
  Bias U B (C/(log U)^j) u ∨ Bias V B (C/(log V)^j) v ∨ Bias N B (C/(log N)^j) G
/-- Moment loss in logarithms. -/ def toll (k : ℕ) : ℕ := 5 + 2^(4*k+2)
/-- Total loss from low conductors. -/ def leakage (k B : ℕ) := 10 + 2*toll k + toll B
/-- Exponent for splitting conductors. -/ def splitDegree (k b a : ℕ) := leakage k b + (a+1)
/-- Sufficient logarithmic precision. -/ def required (k b a : ℕ) := 8*splitDegree k b a + 1

private theorem mapBias {U E : ℝ} {B : ℕ} {u : ℕ → ℂ} (h : Bias U B E u) :
    Complements.Central.Bias U B E u :=
  fun I hI => h I ⟨hI.sub, hI.between⟩

private theorem mapOne {U V N : ℝ} {u v G : ℕ → ℂ} {B j : ℕ} (h : OnOne U V N u v G B j C) :
    Complements.Central.OnOne U V N u v G B j C :=
  h.imp mapBias (Or.imp mapBias mapBias)

/-- Ordinary discrepancy in the original range. -/
theorem corollary_11_2 (ha : a ≠ 0) (A : ℝ) (k B : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      Centered C Y M → Centered C Y N → Centered C Y Q → M*N ≤ C*Y^2 →
      Short M U V → Mild C k U u → Mild C k V v → Mild C k N G →
      OnOne U V N u v G B (required k B ⌈A⌉₊) C →
      ordinary a Q U V N u v G ≤ C*Y^2/(log Y)^A := by
  refine (Complements.Central.corollary_11_2 ha A k B hC).mono ?_
  intro Y H M N Q U V u v G hm hn hq hmn hs hu hv hg h
  exact H hm hn hq hmn hs hu hv hg (mapOne h)

/-- Relative logarithmic saving without a size relation between MN and Y². -/
theorem corollary_11_2_stronger (A : ℝ) (k B : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ {a : ℤ} {M N Q U V : ℝ} {u v G : ℕ → ℂ},
      a ≠ 0 → |(a:ℝ)| ≤ Y^step → inRange Y skew M → inRange Y skew N →
      inRange Y skew Q → Short M U V → Mild C k U u → Mild C k V v → Mild C k N G →
      OnOne U V N u v G B (required k B ⌈A⌉₊) C →
      ordinary a Q U V N u v G ≤ M*N/(log Y)^A := by
  refine (Complements.Central.corollary_11_2_stronger A k B hC).mono ?_
  intro Y H a M N Q U V u v G ha ha' hm hn hq hs hu hv hg h
  exact H ha ha' hm hn hq hs hu hv hg (mapOne h)
end KloostermanRecord.Central

/-! ## B.1. Discrepancy on an interior product of rough intervals -/
namespace KloostermanRecord.RoughIntervals
/-- Natural numbers in (N,2N]. -/
def dyadicIoc (N : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊
/-- Every prime factor exceeds z. -/
def IsRoughGt (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)
end KloostermanRecord.RoughIntervals

namespace KloostermanRecord.RoughIntervals.Single
/-- Roughness threshold x^0.16. -/ def bpZ (x : ℝ) : ℝ := x ^ ((4:ℝ) / 25)
end KloostermanRecord.RoughIntervals.Single

namespace KloostermanRecord.RoughBox
open RoughIntervals RoughIntervals.Single
variable {a : ℤ} {A : ℝ}
/-- Lower endpoint for Q. -/ def low (x B : ℝ) := Real.sqrt x / (2 * (log x) ^ B)
/-- Coprime moduli in (Q,2Q]. -/
def moduli (a : ℤ) (Q : ℝ) :=
  (dyadicIoc Q).filter (fun q => q.Coprime a.natAbs)
/-- Class indicator minus the coprime average. -/
def Δ (a : ℤ) (q n : ℕ) : ℝ :=
  (if (q:ℤ) ∣ (n:ℤ)-a then 1 else 0) -
    (if n.Coprime q then 1/(q.totient:ℝ) else 0)
/-- Integers above one in the interval with all prime factors above x^0.16. -/
def sifted (x : ℝ) (l U : ℕ) :=
  (Ioc l U).filter (fun n => 1 < n ∧ IsRoughGt (bpZ x) n)
/-- An interval of rough numbers or the singleton used for a missing factor. -/
def Factor (x : ℝ) (I : Finset ℕ) : Prop :=
  I = {1} ∨ ∃ l U : ℕ, I = sifted x l U
/-- Every supported product lies in (x,2x]. -/
def Interior (x : ℝ) (I J K : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K,
    x < ((i*j*k : ℕ):ℝ) ∧ ((i*j*k : ℕ):ℝ) ≤ 2*x
/-- Sum over moduli of the absolute errors of the triple products. -/
def discrepancy (a : ℤ) (S I J K : Finset ℕ) :=
  ∑ q ∈ S, |∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, Δ a q (i*j*k)|

/-- The original level with no restriction on the relative side lengths. -/
theorem lemma_B_1 (ha : a ≠ 0) (hA : 0 < A) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {Q : ℝ} {I J K : Finset ℕ},
      low x B ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + 11/1000000000000000000) →
      Factor x I → Factor x J → Factor x K → Interior x I J K →
      discrepancy a (moduli a Q) I J K ≤ C * x / (log x)^A :=
  Complements.RoughBox.lemma_B_1 ha hA B

/-- The enlarged range through Q = x^0.500001 and arbitrary subfamilies of moduli. -/
theorem lemma_B_1_stronger (ha : a ≠ 0) (hA : 0 < A) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {Q : ℝ} {S I J K : Finset ℕ},
      low x B ≤ Q → Q ≤ x ^ ((1:ℝ)/2 + 1/1000000) → S ⊆ moduli a Q →
      Factor x I → Factor x J → Factor x K → Interior x I J K →
      discrepancy a S I J K ≤ C * x / (log x)^A :=
  Complements.RoughBox.lemma_B_1_stronger ha hA B
end KloostermanRecord.RoughBox

end
