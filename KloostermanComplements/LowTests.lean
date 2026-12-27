module

public import KloostermanComplements.RowBounds
public import KloostermanComplements.Fits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the number and heights of the interval cuts -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Light (w : Setting) (s : Finset Face) (n : ℕ) : Prop where
  count : s.card ≤ n
  low : ∀ f ∈ s, Face.low w.height f

structure Short (w : Setting) (c : Coord) : Prop where
  a : size c.a ≤ w.K^5
  b : size c.b ≤ w.K^5
  d : Cap w.K 5 c.d

variable {w : Setting} {v : Tag} {D : ℤ} {s t : Finset Face} {n m : ℕ}

theorem Light.join (hs : Light w s n) (ht : Light w t m) : Light w (s ∪ t) (n+m) :=
  ⟨(card_union_le _ _).trans (Nat.add_le_add hs.count ht.count),
    fun f hf => (mem_union.mp hf).elim (hs.low f) (ht.low f)⟩

theorem Short.scale {d : ℤ} {a : Point} (hd : Cap w.K 5 d) (ha : size a ≤ w.K^5) :
    size (d • a) ≤ w.height := by
  rw [size_mul]
  have hp := w.Kpos
  exact (mul_le_mul hd.top ha (size_nonneg _) (by positivity)).trans
    (by rw [← pow_add];exact w.hle (by decide))

theorem Short.light {c : Coord} (h : Short w c) (M : ℝ) : Light w (c.cuts M) 2 := by
  refine ⟨c.cut_card _,?_⟩
  intro f hf
  simp only [Coord.cuts,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl
  · exact ⟨Short.scale h.d.neg h.a,Short.scale h.d.neg h.b⟩
  · exact ⟨Short.scale h.d h.a,Short.scale h.d h.b⟩

theorem m_short (w : Setting) : Short w mCoord := by
  have hh := one_le_pow₀ (n := 5) w.Kone
  have ht := w.Kpos
  constructor <;> simp [size,mCoord,Cap,hh];positivity

theorem m'_short (w : Setting) : Short w m'Coord := by
  have hh := one_le_pow₀ (n := 5) w.Kone
  have ht := w.Kpos
  constructor <;> simp [size,m'Coord,Cap,hh];positivity

namespace Valid
variable (h : Valid w D v)
include h

theorem short_n (f : RowTag) (hp : Cap w.K 1 f.p) (hr : Cap w.K 1 f.r) :
    Short w (v.nCoord w.a D f) := by
  have hh := w.Kpos
  have hu := h.base_bound
  constructor
  · change size (-(v.base w.a)) ≤ _
    have he : size (-(v.base w.a)) = size (v.base w.a) := by simp [size]
    rw [he];exact hu.trans (pow_le_pow_right₀ w.Kone (by decide))
  · change size (f.p • v.base w.a) ≤ _
    rw [size_mul]
    exact (mul_le_mul hp.top hu (size_nonneg _) (by positivity)).trans
      (by rw [← pow_add];exact pow_le_pow_right₀ w.Kone (by decide))
  · exact (h.minor.mul hr).weaken w.Kone (by decide)

theorem faces_light : Light w (v.faces w D) 16 := by
  have hu : size (0 : Point) ≤ w.K^5 := by
    have := w.Kpos
    simp [size];positivity
  have hb := h.base_bound.trans (pow_le_pow_right₀ w.Kone (by decide : 2 ≤ 5))
  have hq : Short w (v.qCoord w.a D) :=
    ⟨hu,hb,h.minor.weaken w.Kone (by decide)⟩
  have hQ : Short w (v.QCoord w.a D) :=
    ⟨hb,hu,(h.minor.mul h.ell).weaken w.Kone (by decide)⟩
  have ht : Short w (v.tCoord w.a D) :=
    ⟨h.alpha_bound,hu,h.den_bound.weaken w.Kone (by decide)⟩
  have ht' : Short w (v.t'Coord w.a D) :=
    ⟨h.beta_bound,hu,h.den'_bound.weaken w.Kone (by decide)⟩
  exact ((m_short w).light w.M).join (((m'_short w).light w.M).join
    ((hq.light w.Q).join ((hQ.light w.Q).join
    (((h.short_n v.one h.prime h.ratio).light w.N).join
    (((h.short_n v.two h.prime' h.ratio').light w.N).join
    ((ht.light w.M).join (ht'.light w.M)))))))

end Valid

end Amplification

end
end
end Complements
