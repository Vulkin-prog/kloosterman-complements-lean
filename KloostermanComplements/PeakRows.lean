module

public import KloostermanComplements.PacketBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the heaviest minor packet independently in each row -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}

def winner {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → ℝ) :=
  (univ.exists_max_image F univ_nonempty).choose

theorem win_max {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → ℝ) (i : ι) :
    F i ≤ F (winner F) := (univ.exists_max_image F univ_nonempty).choose_spec.2 i (mem_univ _)

def eligible (M N Z b : ℝ) (q i : ℤ) (α : ZMod p) :=
  Near (i*(q*frac α)-b) (Z/N) ∧ ¬Simple Z (Z^41/(M*N)) (q*frac α)

def offer (M N Z b r : ℝ) (q i : ℤ) (W : ZMod p → ℂ) (α : ZMod p) :=
  if eligible M N Z b q i α then portion W r (q*frac α) q else 0

def peak (M N Z b r : ℝ) (q i : ℤ) (W : ZMod p → ℂ) :=
  let F := offer M N Z b r q i W
  F (winner F)

theorem peak_nn (M N Z b r : ℝ) (q i : ℤ) (W : ZMod p → ℂ) :
    0 ≤ peak M N Z b r q i W := by
  unfold peak offer
  dsimp only
  split
  · exact portion_nn ..
  exact le_rfl

theorem peak_greatest (he : eligible M N Z b q i α) (W : ZMod p → ℂ) (r : ℝ) :
    portion W r (q*frac α) q ≤ peak M N Z b r q i W := by
  exact (le_of_eq (show portion W r (q*frac α) q = offer M N Z b r q i W α by
    rw [offer,ite_eq_left he])).trans (win_max _ α)

structure PacketRoom (p : ℕ) (M N B r : ℝ) : Prop where
  bp : 0 < B
  hz : Threshold 32 (B^4)
  hm : (B^4)^85 ≤ M
  hn : M ≤ N
  hr : 8*r ≤ B^4/(M*N)
  hw : Width p r

omit [NeZero p] in
theorem PacketRoom.large (ht : PacketRoom p M N B r) : 800 ≤ M :=
  le_trans ((le_trans (by norm_num) ht.hz.big).trans
    (le_self_pow₀ ht.hz.one (by decide : 85 ≠ 0))) ht.hm

theorem peak_total (ht : PacketRoom p M N B r)
    (hg : UnitBound g) (θ : ZMod p) (b : ℝ) (q : ℤ) :
    ∑ i ∈ dyad M, peak M N (B^4) b r q i (derivative g θ i) ≤ 6600*M/B := by
  let W i := derivative g θ i
  let a i := winner (offer M N (B^4) b r q i (W i))
  let s := (dyad M).filter fun i => eligible M N (B^4) b q i (a i)
  let f (i : ℤ) := q * frac (a i)
  have he : Minor M N (B^4) b s f :=
    ⟨ht.hz,ht.hm,ht.hn,filter_subset _ _,fun _ hi => (mem_filter.mp hi).2.1,
      fun _ hi => (mem_filter.mp hi).2.2⟩
  refine le_trans (le_of_eq ?_) (minor_total (strip ht.large) ht.bp he ht.hr ht.hw hg θ q)
  unfold s
  rw [sum_filter]
  exact sum_congr rfl fun _ _ => rfl

end Products

end
end
end Complements
