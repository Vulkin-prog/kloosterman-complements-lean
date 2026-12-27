module

public import KloostermanComplements.AuxiliaryPrimes
public import KloostermanComplements.DirectMinor
public import KloostermanComplements.KeyPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact set of amplified summands and its first pairing -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

@[ext] structure Atom where
  q : ℤ
  n : ℤ
  m : ℤ
  p : ℤ
deriving DecidableEq

structure Admits (w : Setting) (a : Atom) : Prop where
  q : a.q ∈ dyad w.Q
  n : a.n ∈ dyad w.N
  m : a.m ∈ dyad w.M
  p : a.p ∈ w.pool
  cop : IsCoprime a.q w.a
  rel : a.q ∣ a.m*a.n-w.a

def pack (z : ℤ × ℤ × ℤ × ℤ) := Atom.mk z.1 z.2.1 z.2.2.1 z.2.2.2

theorem pack_inj : Function.Injective pack := by
  rintro ⟨q,n,m,p⟩ ⟨q',n',m',p'⟩
  simp [pack]

def samples (w : Setting) :=
  (((dyad w.Q ×ˢ dyad w.N ×ˢ dyad w.M ×ˢ w.pool).image pack).filter
    (fun a => IsCoprime a.q w.a ∧ a.q ∣ a.m*a.n-w.a))

abbrev Link := Atom × Atom
def key (a : Atom) := (a.n,a.q*a.p % a.n)
def links (w : Setting) := matching (samples w) key

variable {w : Setting} {a : Atom} {e : Link}

@[simp] theorem mem_samples : a ∈ samples w ↔ Admits w a := by
  rw [samples,mem_filter]
  constructor
  · rintro ⟨hh,hc,hr⟩
    obtain ⟨⟨q,n,m,p⟩,hi,rfl⟩ := mem_image.mp hh
    simp only [mem_product] at hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hc,hr⟩
  · intro h
    exact ⟨mem_image.mpr ⟨(a.q,a.n,a.m,a.p),mem_product.mpr ⟨h.q,
      mem_product.mpr ⟨h.n,mem_product.mpr ⟨h.m,h.p⟩⟩⟩,rfl⟩,h.cop,h.rel⟩

namespace Admits
variable (ha : Admits w a)
include ha

theorem qpos : 0 < a.q := w.positive w.qRange ha.q
theorem npos : 0 < a.n := w.positive w.nRange ha.n
theorem mpos : 0 < a.m := w.positive w.mRange ha.m
theorem ppos : 0 < a.p := w.pool_pos ha.p
theorem prime : Prime a.p := (w.pool_prime ha.p).1

theorem qm : IsCoprime a.q a.m := (coprime_on_support ha.cop ha.rel).1
theorem qn : IsCoprime a.q a.n := (coprime_on_support ha.cop ha.rel).2

theorem qsize : w.lower < (a.q:ℝ) ∧ (a.q:ℝ) ≤ w.upper := w.bounds w.qRange ha.q
theorem nsize : w.lower < (a.n:ℝ) ∧ (a.n:ℝ) ≤ w.upper := w.bounds w.nRange ha.n
theorem msize : w.lower < (a.m:ℝ) ∧ (a.m:ℝ) ≤ w.upper := w.bounds w.mRange ha.m
theorem psize : w.L < (a.p:ℝ) ∧ (a.p:ℝ) ≤ 64*w.L := (w.pool_prime ha.p).2

end Admits

def productDiff (e : Link) := e.1.q*e.1.p - e.2.q*e.2.p
def ratio (e : Link) := productDiff e / e.1.n
def companion (w : Setting) (e : Link) :=
  second w.a e.1.q e.1.p (ratio e) e.1.n e.1.m
def offset (w : Setting) (e : Link) :=
  slope e.2.q e.1.p (ratio e) (companion w e) e.2.m

structure Linked (w : Setting) (e : Link) : Prop where
  left : Admits w e.1
  right : Admits w e.2
  common : e.1.n = e.2.n
  congr : e.1.n ∣ productDiff e

@[simp] theorem mem_links : e ∈ links w ↔ Linked w e := by
  rw [links,mem_matching,mem_samples,mem_samples,key,key,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,hn,he⟩
    rw [← hn] at he
    exact ⟨ha,hb,hn,Int.modEq_iff_dvd.mp (Int.ModEq.symm he)⟩
  · intro h
    refine ⟨h.left,h.right,h.common,?_⟩
    rw [← h.common]
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr h.congr)

end Amplification

end
end
end Complements
