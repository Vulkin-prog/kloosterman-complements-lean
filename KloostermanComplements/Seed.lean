module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
Selected finite steps of the proof for Kloosterman fractions with linear weights.
Brice Pouly. Substantial assistance from OpenAI Codex (GPT-6). CC BY 4.0.
Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
These results verify algebraic reductions. The analytic estimates and the
prime distribution theorem are not formalized.
-/

@[expose] public section
namespace Complements
open Finset
noncomputable section

section Ring
variable {R : Type*} [CommRing R]

def dot (l x : R × R) := l.1*x.1 + l.2*x.2
def det (x y : R × R) := x.1*y.2 - x.2*y.1
def perp (l : R × R) := (-l.2, l.1)
def shift (x y : R × R) (c : R) := (x.1+c*y.1, x.2+c*y.2)
def act (A : (R × R) × (R × R)) (x : R × R) := (dot A.1 x, dot A.2 x)

theorem shift_eval (l x y : R × R) (c : R) :
    dot l (shift x y c) = dot l x + c*dot l y := by
  simp only [dot, shift]
  ring

theorem shift_det (x y : R × R) (c : R) : det x (shift y x c) = det x y := by
  simp only [det, shift]
  ring

theorem transport (A : (R × R) × (R × R)) (x y : R × R) (c : R) :
    det (act A x) (act A (shift y x c)) = det A.1 A.2 * det x y := by
  have aux (w : R × R) : det (act A x) (act A w) = det A.1 A.2 * det x w := by
    simp only [det, act, dot]
    ring
  rw [aux, shift_det]

theorem minor (l r h w : R × R) :
    dot l h * dot r w - dot l w * dot r h = det l r * det h w := by
  simp only [dot, det]
  ring

theorem invariance (l v : R × R) (d : R) : dot l (shift v (perp l) d) = dot l v := by
  rw [shift_eval]
  simp only [dot, perp]
  ring

theorem changed_boundary (x y u v b c d : R) :
    (b^2*x+b*c*y+b*d*u+c*d*v)*v - (b*y+d*v)*(b*u+c*v) =
        b^2 * (x*v-y*u) := by ring

/-- The window equations yield the cross relation. -/
theorem incidence (x y a b ζ ξ α : R) :
    ((x+y-a)*(ξ+ζ-α)-b) - (x*ξ-b) - (y*ζ-b) + (a*α-b) =
    (x-a)*(ζ-α)+(y-a)*(ξ-α) := by ring

/-- Elimination of the first frequency, leaving a small real error -/
theorem scales (r s u v y a f α : R) :
    s*(r*(f-α)+(y-a)*u) + (y-a)*(r*v-s*u) = r*(s*(f-α)+(y-a)*v) := by ring

/-- Twist written with a lift of the inverse. The product d*q need not
    be squarefree and q and d need not be coprime. -/
theorem phase_split (d a j h q w t : R) :
    a*j*d*w - a*(d*j-h*q)*(w+t*q)-a*h*(w+t*q)*q =
    d*q*(-a*j*t) := by ring

end Ring

section Tetrahedra
variable {G : Type*} [AddCommGroup G]

/-- Signed total and three upper-face sums on the lower tetrahedron. -/
def lower (t : G × G × G × G) : G × G × G × G :=
  let (a,b,c,d) := t
  (a-b-c-d,-b,-c,-d)

def invLower (t : G × G × G × G) : G × G × G × G :=
  let (s,u,v,w) := t
  (s-u-v-w,-u,-v,-w)

/-- Vertex order 110,101,011,111 on the upper tetrahedron. -/
def upper (t : G × G × G × G) : G × G × G × G :=
  let (i,j,k,l) := t
  (i+j+k-l,i+j-l,i+k-l,j+k-l)

def invUpper (t : G × G × G × G) : G × G × G × G :=
  let (s,u,v,w) := t
  (s-w,s-v,s-u,s+s-u-v-w)

theorem lower_unimodular (t : G × G × G × G) :
    invLower (lower t) = t ∧ lower (invLower t) = t := by
  obtain ⟨a,b,c,d⟩ := t
  constructor <;> simp only [invLower, lower, Prod.mk.injEq] <;> exact ⟨by abel,by abel,by abel,by abel⟩

theorem upper_unimodular (t : G × G × G × G) :
    invUpper (upper t) = t ∧ upper (invUpper t) = t := by
  obtain ⟨a,b,c,d⟩ := t
  constructor <;> simp only [invUpper, upper, Prod.mk.injEq] <;> exact ⟨by abel,by abel,by abel,by abel⟩

end Tetrahedra

section Field
variable {F : Type*} [Field F]

def correction (l h w : F × F) := -(dot l w) / (dot l h)

/-- The unique correction when the first column is nonzero on this row. -/
theorem valid (l h w : F × F) (z : F) (hl : dot l h ≠ 0) :
    dot l (shift w h z) = 0 ↔ z = correction l h w := by
  rw [shift_eval, correction, eq_div_iff hl, add_comm, add_eq_zero_iff_eq_neg]

/-- At a pole and for nonzero determinant a nonzero row cannot be corrected. -/
theorem pole (l h w : F × F) (z : F) (hl : dot l h = 0)
    (hl' : l ≠ 0) (hd : det h w ≠ 0) : dot l (shift w h z) ≠ 0 := by
  rw [shift_eval, hl, mul_zero, add_zero]
  intro hw
  have aux (r : F × F) : det l r = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hd
    rw [← minor l r h w, hl, hw, zero_mul, zero_mul, sub_zero]
  apply hl'
  apply Prod.ext
  · simpa [det] using aux (0, 1)
  · simpa [det] using aux (1, 0)

/-- Difference of two corrections, with oriented determinant. -/
theorem difference (l r h w : F × F) (hl : dot l h ≠ 0) (hr : dot r h ≠ 0) :
    correction l h w - correction r h w =
        det h w * det l r / (dot l h * dot r h) := by
  rw [mul_comm (det h w), ← minor l r h w]
  unfold correction
  field_simp
  ring

theorem change_origin (l h w : F × F) (t : F) (hl : dot l h ≠ 0) :
    correction l h (shift w h t) = correction l h w - t := by
  simp only [correction, shift_eval]
  field_simp
  ring

/-- All rows of a rank-one matrix use the same correction. -/
theorem simultaneous (l r h w : F × F) (hl : dot l h ≠ 0) (hr : det l r = 0) :
    dot r (shift w h (correction l h w)) = 0 := by
  apply (mul_eq_zero.mp _).resolve_left hl
  have h0 := (valid l h w (correction l h w) hl).mpr rfl
  have m := minor l r h (shift w h (correction l h w))
  simpa only [h0, hr, zero_mul, sub_zero] using m

/-- The step normal to a transported row moves only the other coordinate,
    and runs through that entire axis over the auxiliary field. -/
theorem axis (l r a v : F × F) (d : F) (hd : d ≠ 0)
    (ha : det a l = 0) (hb : det a r ≠ 0) :
    (∀ t : F, dot l (shift v (perp a) (d*t)) = dot l v) ∧
    Function.Bijective (fun t : F => dot r (shift v (perp a) (d*t))) := by
  have key (b : F × F) : dot b (perp a) = det a b := by
    simp only [perp, dot, det]
    ring
  constructor
  · intro t
    rw [shift_eval, key, ha, mul_zero, add_zero]
  constructor
  · intro x y he
    simp only [shift_eval, key, add_right_inj] at he
    exact mul_left_cancel₀ hd (mul_right_cancel₀ hb he)
  · intro y
    refine ⟨(y-dot r v)/det a r/d, ?_⟩
    dsimp only
    rw [shift_eval, key]
    field_simp
    ring

/-- The factorisation of the alternating exponent on a rectangular cube.
    It is used away from the poles, where the original kernel is supported. -/
theorem rectangular {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u a : ι → F) (v b : κ → F) (c : F) :
    (∑ i ∈ I, ∑ j ∈ J, (a i*b j)*(c/(u i*v j))) =
        c * (∑ i ∈ I, a i/u i) * (∑ j ∈ J, b j/v j) := by
  simp only [Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, mul_inv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem scaling {ι : Type*} (I : Finset ι) (a u : ι → F) (b : F) :
    (∑ i ∈ I, a i / (b*u i)) = b⁻¹ * ∑ i ∈ I, a i / u i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Quantitative non-degeneracy for the common centre in the exact case. -/
theorem reciprocal_gap (a x y : F) (ha : a ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hd : x+y-a ≠ 0) :
    1/a+1/(x+y-a)-1/x-1/y = (x-a)*(y-a)*(x+y)/(a*(x+y-a)*x*y) := by
  field_simp
  ring

end Field

end
end Complements

end
