module

public import KloostermanComplements.LinearPeel
public import KloostermanComplements.ParallelogramBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parallelograms forced by a box of narrow packets -/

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

def tube (s : Finset ℤ) (f : ℤ → ℝ) (q : ℤ) (r : ℝ) (V : Cylinder h p → ℂ) :=
  ∀ z ξ, row V z ξ ≠ 0 → height z ∈ s ∧ Near (q*frac ξ-f (height z)) r

theorem near_difference {a b : ℝ} (ha : Near (q*frac α-a) r) (hb : Near (q*frac β-b) r) :
    Near (q*frac (α-β)-(a-b)) (2*r) :=
  ((ha.sub hb).add ((mod_sub α β).mul q)).change (by ring) (by linarith)

omit [NeZero h] in
theorem row_product (hr : row (diff V v) z ξ ≠ 0) :
    ∃ α, row V z α ≠ 0 ∧ row V (z+v.1) (α-ξ) ≠ 0 := by
  let F (x : ZMod p) := V (z,x)
  let G (x : ZMod p) := V (z+v.1,x)
  change ft (fun x => F x*star (G (x+v.2))) ξ ≠ 0 at hr
  rw [ft_product F (fun x => G (x+v.2))] at hr
  obtain ⟨α,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hr
  rw [ft_shift] at ha
  exact ⟨α,left_ne_zero_of_mul ha,left_ne_zero_of_mul
    (star_ne_zero.mp (right_ne_zero_of_mul ha))⟩

omit [NeZero h] in
theorem tube.difference (ht : tube s f q r V) (hr : row (diff V v) z ξ ≠ 0) :
    height z ∈ s ∧ height (z+v.1) ∈ s ∧
    Near (q*frac ξ-(f (height z)-f (height (z+v.1)))) (2*r) := by
  obtain ⟨α,hα,hβ⟩ := row_product hr
  obtain ⟨ha,hb⟩ := ht _ _ hα
  obtain ⟨hx,hy⟩ := ht _ _ hβ
  have hh := near_difference hb hy
  rw [sub_sub_cancel] at hh
  exact ⟨ha,hx,hh⟩

def rowBox (V : Cylinder h p → ℂ) (v w : Cylinder h p) (z : ZMod h) :=
  𝔼 x, diff (diff V v) w (z,x)

omit [NeZero h] in
theorem common_mode (hr : rowBox V v w z ≠ 0) :
    ∃ ξ, row (diff V v) z ξ ≠ 0 ∧ row (diff V v) (z+w.1) ξ ≠ 0 := by
  let F (x : ZMod p) := diff V v (z,x)
  let G (x : ZMod p) := diff V v (z+w.1,x)
  change (𝔼 x, F x*star (G (x+w.2))) ≠ 0 at hr
  rw [pairing F (fun x => G (x+w.2))] at hr
  obtain ⟨α,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hr
  rw [ft_shift] at ha
  exact ⟨α,left_ne_zero_of_mul ha,left_ne_zero_of_mul
    (star_ne_zero.mp (right_ne_zero_of_mul ha))⟩

theorem tube.para (ht : tube s f q r V) (hi : s ⊆ dyad M) (hp : 0 < M) (hh : 4*M < h)
    (hr : rowBox V v w z ≠ 0) :
    Para s f (4*r) (height z) (height (z+v.1)) (height (z+w.1)) := by
  obtain ⟨ξ,ha,hb⟩ := common_mode hr
  obtain ⟨ha,hx,he⟩ := ht.difference ha
  obtain ⟨hy,hd,hf⟩ := ht.difference hb
  have hu := unwrap hp hh (show z+w.1+v.1 = z+v.1+(z+w.1)-z by abel) (hi ha) (hi hx) (hi hy)
  rw [hu] at hd hf
  exact ⟨ha,hx,hy,hd,(hf.sub he).change (by ring) (by linarith)⟩

end Products

end
end
end Complements
