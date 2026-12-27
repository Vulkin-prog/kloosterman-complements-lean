module

public import KloostermanComplements.TubeDraw
public import KloostermanComplements.DyadicScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the correlation with packets away from rational centres -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero h] [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}

structure Strip (h T : ℕ) (M : ℝ) : Prop where
  mp : 0 < M
  lower : 4*M < h
  upper : (h:ℝ) ≤ 11*M
  tLower : M ≤ 800*T
  tUpper : (T:ℝ) ≤ M

theorem strip (hm : 800 ≤ M) : Strip ⌈10*M⌉₊ ⌊M/400⌋₊ M := by
  obtain ⟨hl,hu,ht,ht'⟩ := periods_exist hm
  exact ⟨by linarith, by linarith, hu,ht,by linarith⟩

omit [NeZero h] in
theorem Strip.ne (ht : Strip h T M) : NeZero h ∧ NeZero T := by
  have hh : (0:ℝ) < h := by linarith [ht.mp,ht.lower]
  have hi : (0:ℝ) < T := by linarith [ht.mp,ht.tLower]
  exact ⟨⟨Nat.ne_of_gt (by exact_mod_cast hh)⟩,⟨Nat.ne_of_gt (by exact_mod_cast hi)⟩⟩

omit [NeZero h] in
theorem Strip.th (ht : Strip h T M) : T ≤ h := by
  exact_mod_cast (show (T:ℝ) ≤ h by linarith [ht.mp,ht.lower,ht.tUpper])

structure Minor (M N Z b : ℝ) (s : Finset ℤ) (f : ℤ → ℝ) : Prop where
  hz : Threshold 32 Z
  hm : Z^85 ≤ M
  hn : M ≤ N
  sub : s ⊆ dyad M
  win : ∀ i ∈ s, Near (i*f i-b) (Z/N)
  away : ∀ i ∈ s, ¬Simple Z (Z^41/(M*N)) (f i)

theorem Minor.count (ht : Minor M N Z b s f) :
    ((Rows.triples s f (Z/(M*N))).card:ℝ) ≤ M^3/Z := by
  have hz := zero_lt_one.trans_le ht.hz.one
  by_contra! h
  have he : 41*32^2 ≤ Z := le_trans (by norm_num) ht.hz.big
  have hc : 32*M^3/(32*Z) = M^3/Z := by field_simp
  obtain ⟨a,ha,he⟩ := extract_vertex ht.hz (by norm_num) he ht.hm ht.hn ht.sub ht.win
    (hc.trans_lt h)
  exact ht.away a ha he

omit [NeZero h] in
theorem Strip.ratio (ht : Strip h T M) (hb : 0 < B) :
    M^3/B^4 / ((T:ℝ)^2*h) ≤ (100/B)^4 := by
  have hp := ht.mp
  have hh : (0:ℝ) < h := by linarith [ht.lower]
  have hi : (0:ℝ) < T := by linarith [ht.tLower]
  have he := mul_le_mul (pow_le_pow_left₀ hp.le ht.tLower 2)
    (show M ≤ h by linarith [ht.lower]) hp.le (by positivity)
  field_simp
  linarith [show 0 ≤ (T:ℝ)^2*h by positivity]

theorem minor_bound (ht : Strip h T M) (hb : 0 < B)
    (hs : Minor M N (B^4) b s f) (hr : 4*r ≤ B^4/(M*N))
    (hf : tube s f q r V) (hu : UnitBound V) (hl : confined M V)
    (hg : UnitBound g) (θ θ' : ZMod p) :
    ‖𝔼 z, V z*star (twin g θ θ' z)‖ ≤ 100/B := by
  have := ht.ne.2
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  refine (twin_bound ht.tUpper ht.lower hl hg θ θ').trans
    ((two_sparse ht.th ht.lower ht.mp hs.sub hf hu θ θ' hr).trans ?_)
  exact (div_le_div_of_nonneg_right hs.count (by positivity)).trans (ht.ratio hb)

end Products

end
end
end Complements
