module

public import KloostermanComplements.BadVertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting the common residue from four rational approximations -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

structure Piece (M N Z b : ℝ) (i : ℤ) (t : ℝ) where
  q : ℤ
  r : ℝ
  e : ℝ
  pq : 0 < q
  upper : (q:ℝ) ≤ Z^37
  row : i ∈ dyad M
  rational : Near (q*(t-r)) 0
  residue : Near (i*t-b-e) 0
  tail : |q*r| ≤ Z^47/M^2
  window : |e| ≤ Z/N

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}
variable {i j : ℤ} {t u : ℝ}

theorem piece (hi : i ∈ dyad M) (hw : Near (i*t-b) (Z/N))
    (hr : Simple Z (Z^47/M^2) t) : Nonempty (Piece M N Z b i t) := by
  obtain ⟨q,hq,hb,k,hk⟩ := hr
  obtain ⟨l,hl⟩ := hw
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  let r := (q*t-k)/q
  have he : (q:ℝ)*r = q*t-k := mul_div_cancel₀ _ (ne_of_gt hp)
  exact ⟨q,r,i*t-b-l,hq,hb,hi,(Near.int k).change (by linarith) le_rfl,
    (Near.int l).change (by ring) le_rfl,he.symm ▸ hk,hl⟩

namespace Piece

variable (p : Piece M N Z b i t) (v : Piece M N Z b j u)

def gamma := i*p.r-p.e

theorem qp : (0:ℝ) < p.q := by exact_mod_cast p.pq

theorem mod_gamma : Near (p.q*(p.gamma-b)) 0 := by
  exact ((p.residue.mul p.q).sub (p.rational.mul i)).change
    (by unfold gamma;ring) (by simp)

theorem gamma_bound (hz : 1 ≤ Z) (hm : 1 ≤ M) (hn : M ≤ N) :
    |p.q*p.gamma| ≤ 3*Z^47/M := by
  have hm' := zero_lt_one.trans_le hm
  have hz' := zero_lt_one.trans_le hz
  have hq := p.qp
  unfold gamma
  rw [mul_sub,mul_left_comm]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul (p.q:ℝ) p.e,abs_of_pos hq]
  refine (add_le_add (mul_le_mul (dyad_abs hm p.row) p.tail (abs_nonneg _) (by positivity))
    (mul_le_mul p.upper (p.window.trans
      (div_le_div_of_nonneg_left hz'.le hm' hn)) (abs_nonneg _) (by positivity))).trans ?_
  have hi : 1 ≤ Z^9 := one_le_pow₀ hz
  field_simp
  linarith

theorem same_gamma (hz : 12 ≤ Z) (hm : Z^85 ≤ M) (hn : M ≤ N) :
    p.gamma = v.gamma := by
  have h1 : 1 ≤ Z := by linarith
  have hz' := zero_lt_one.trans_le h1
  have hM : 1 ≤ M := (one_le_pow₀ h1).trans hm
  have hm' := zero_lt_one.trans_le hM
  have he : Near ((p.q:ℝ)*v.q*(p.gamma-v.gamma)) 0 :=
    ((p.mod_gamma.mul v.q).sub (v.mod_gamma.mul p.q)).change (by ring) (by simp)
  have hsmall : |(p.q:ℝ)*v.q*(p.gamma-v.gamma)| ≤ 1/2 := by
    rw [mul_sub,show (p.q:ℝ)*v.q*p.gamma = v.q*(p.q*p.gamma) by ring,mul_assoc]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul (p.q:ℝ) (v.q*v.gamma),abs_of_pos p.qp,abs_of_pos v.qp]
    refine (add_le_add
      (mul_le_mul v.upper (p.gamma_bound h1 hM hn) (abs_nonneg _) (by positivity))
      (mul_le_mul p.upper (v.gamma_bound h1 hM hn) (abs_nonneg _) (by positivity))).trans ?_
    have ht := (mul_le_mul_of_nonneg_right hz (show 0 ≤ Z^84 by positivity)).trans_eq
      (show Z*Z^84 = Z^85 by ring)
    field_simp
    linarith [ht.trans hm]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp
    (he.small hsmall))).resolve_left (mul_ne_zero p.qp.ne' v.qp.ne'))

end Piece

end Rows

end
end
end Complements
