module

public import KloostermanComplements.FourTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reciprocal gap isolates the common real lift -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

def reciprocal (a d x y : ℝ) := 1/a+1/d-1/x-1/y

theorem reciprocal_gap {M B Z a d x y : ℝ}
    (hm : 0 < M) (hb : 0 < B) (hz : 0 < Z)
    (ha : M < a ∧ a ≤ 2*M) (hd : M < d ∧ d ≤ 2*M)
    (hx : M < x ∧ x ≤ 2*M) (hy : M < y ∧ y ≤ 2*M)
    (he : d = x+y-a) (gx : M/(B*Z) ≤ |x-a|) (gy : M/(B*Z) ≤ |y-a|) :
    1 ≤ 8*B^2*Z^2*M*|reciprocal a d x y| := by
  have ap := hm.trans ha.1
  have dp := hm.trans hd.1
  have xp := hm.trans hx.1
  have yp := hm.trans hy.1
  have h : (x-a)*(y-a)*(x+y) = a*d*x*y*reciprocal a d x y := by
    unfold reciprocal
    field_simp
    rw [he]
    ring
  have hup : a*d*x*y ≤ 16*M^4 := by
    refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul ha.2 hd.2 dp.le (by positivity))
      hx.2 xp.le (by positivity)) hy.2 yp.le (by positivity)) ?_
    exact le_of_eq (by ring)
  have hlo : M/(B*Z)*(M/(B*Z))*(2*M) ≤ 16*M^4*|reciprocal a d x y| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hup (abs_nonneg _))
    rw [← abs_of_pos (show 0 < a*d*x*y by positivity),← abs_mul,← h,abs_mul,abs_mul,
      abs_of_pos (add_pos xp yp)]
    exact mul_le_mul (mul_le_mul gx gy (by positivity) (abs_nonneg _))
      (by linarith [hx.1,hy.1]) (by positivity) (by positivity)
  field_simp at hlo
  linarith

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}

variable {t u v w : ℝ} (p : Piece M N Z b a t) (q : Piece M N Z b d u)
    (r : Piece M N Z b x v) (s' : Piece M N Z b y w)

theorem Piece.gamma_line {g : ℝ} (hm : 0 < M) (hn : M ≤ N) (hg : g = p.gamma) :
    |g*(1/a)-p.r| ≤ Z/(M*N) := by
  have ha := (mem_dyad.mp p.row).1
  have ap := hm.trans ha
  have np := hm.trans_le hn
  rw [hg,show p.gamma*(1/a)-p.r = -p.e/a by unfold gamma;field_simp;ring,
    abs_div,abs_neg,abs_of_pos ap]
  exact ((div_le_div_of_nonneg_right p.window ap.le).trans (div_le_div_of_nonneg_left
    ((abs_nonneg _).trans p.window) hm ha.le)).trans_eq (by ring)

include q r s' in
theorem Piece.isolate (hz : 12 ≤ Z) (hm : Z^85 ≤ M) (hn : M ≤ N)
    (h : Near (t+u-v-w) (Z/(M*N))) (he : d = x+y-a) (hb : 0 < B)
    (gx : M/(B*Z) ≤ |(x:ℝ)-a|) (gy : M/(B*Z) ≤ |(y:ℝ)-a|) :
    |p.gamma| ≤ 40*B^2*Z^3/N := by
  have hz' : 0 < Z := by linarith
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hn' := hm'.trans_le hn
  have hr := reciprocal_gap hm' hb hz' (mem_dyad.mp p.row) (mem_dyad.mp q.row)
    (mem_dyad.mp r.row) (mem_dyad.mp s'.row) (by rw [he];push_cast;rfl) gx gy
  have hg := abs_four (p.gamma_line hm' hn rfl)
    (q.gamma_line hm' hn (p.same_gamma q hz hm hn))
    (r.gamma_line hm' hn (p.same_gamma r hz hm hn))
    (s'.gamma_line hm' hn (p.same_gamma s' hz hm hn))
  have hl : |p.gamma| *|reciprocal a d x y| ≤ 5*(Z/(M*N)) := by
    rw [← abs_mul]
    refine le_trans ?_ ((add_le_add hg (p.four q r s' hz hm h)).trans_eq (by ring))
    refine le_trans (le_of_eq ?_) (abs_add_le ..)
    exact congrArg (fun z : ℝ => |z|) (by unfold reciprocal;ring)
  calc
    _ ≤ |p.gamma| *(8*B^2*Z^2*M*|reciprocal a d x y|) :=
      le_mul_of_one_le_right (abs_nonneg _) hr
    _ = 8*B^2*Z^2*M*(|p.gamma| *|reciprocal a d x y|) := by ring
    _ ≤ 8*B^2*Z^2*M*(5*(Z/(M*N))) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by field_simp;ring

end Rows

end
end
end Complements
