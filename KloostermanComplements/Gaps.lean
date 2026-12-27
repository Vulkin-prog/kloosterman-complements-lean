module

public import KloostermanComplements.Choices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing estimates for choices in a residue class -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι : Type*} {s : Finset ι} {f : ι → ℤ} {P R : ℝ} {w : Setting}

theorem separated (f : ι → ℤ) (hp : 0 < P) (hr : 1 ≤ R)
    (hu : ∀ i ∈ s, |(f i:ℝ)| ≤ R*P)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f i ≠ f j → P ≤ |(f i:ℝ) - f j|) :
    Ways s f (6*R) := by
  have hh : 1 ≤ 2*R := by linarith
  refine FreeNumerator.count_inj (fun z : ℤ => ⌊(z:ℝ)/P⌋) ?_ ?_ ((axis_size hh).trans (by linarith))
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hg := abs_le.mp (hu i hi)
    have ht : -R ≤ (f i:ℝ)/P := (le_div_iff₀ hp).mpr (by linarith [hg.1])
    have hn := (div_le_iff₀ hp).mpr hg.2
    exact mem_axis.mpr (abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((f i:ℝ)/P)],
      by linarith [Int.floor_le ((f i:ℝ)/P)]⟩)
  · intro z hz y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    by_contra hn
    have h1 := Int.floor_le ((f i:ℝ)/P)
    have h2 := Int.lt_floor_add_one ((f i:ℝ)/P)
    rw [he] at h1 h2
    have ht : |((f i:ℝ)-f j)/P| < 1 := by
      rw [sub_div,abs_lt]
      constructor <;> linarith [Int.floor_le ((f j:ℝ)/P),Int.lt_floor_add_one ((f j:ℝ)/P)]
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,one_mul] at ht
    exact ht.not_ge (hd i hi j hj hn)

theorem gap_of_dvd {a b d : ℤ} (ha : a ≠ b) (hd : d ∣ a-b) :
    |(d:ℝ)| ≤ |(a:ℝ)-b| := by
  rw [← Int.cast_sub,← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr ha)

theorem ways_residue {M : ℝ} (f : ι → ℤ) (hb : balanced w.Y w.x M)
    (hm : ∀ i ∈ s, f i ∈ dyad M) {q : ℤ} (hq : w.lower < (q:ℝ))
    (h : ∀ i ∈ s, ∀ j ∈ s, q ∣ f i - f j) : Ways s f (w.x^11) := by
  have hx := w.xp
  refine (separated f w.lower_pos (R := 2*w.x^10)
    (by linarith [one_le_pow₀ (n := 10) w.xone]) ?_ ?_).mono ?_
  · intro i hi
    have he := w.positive hb (hm i hi)
    rw [abs_of_pos (by exact_mod_cast he)]
    exact (mem_dyad.mp (hm i hi)).2.trans (by linarith [Setting.span_le hb])
  · exact fun i hi j hj hn => (hq.le.trans (le_abs_self _)).trans (gap_of_dvd hn (h i hi j hj))
  · calc
      _ = 12*w.x^10 := by ring
      _ ≤ w.x*w.x^10 := by gcongr;linarith [w.big]
      _ = _ := by ring

theorem Admits.m_dvd {a b : Atom} (ha : Admits w a) (hb : Admits w b)
    (hq : a.q = b.q) (hn : a.n = b.n) : a.q ∣ a.m - b.m := by
  apply ha.qn.dvd_of_dvd_mul_right
  have hh := hb.rel
  rw [← hq,← hn] at hh
  simpa only [sub_mul,sub_sub_sub_cancel_right] using dvd_sub ha.rel hh

theorem Admits.n_dvd {a b : Atom} (ha : Admits w a) (hb : Admits w b)
    (hq : a.q = b.q) (hm : a.m = b.m) : a.q ∣ a.n - b.n := by
  apply ha.qm.dvd_of_dvd_mul_left
  have hh := hb.rel
  rw [← hq,← hm] at hh
  simpa only [mul_sub,sub_sub_sub_cancel_right] using dvd_sub ha.rel hh

theorem ways_m (w : Setting) (a : ι → Atom) {q n : ℤ} (hq : w.lower < (q:ℝ))
    (h : ∀ i ∈ s, Admits w (a i) ∧ (a i).q = q ∧ (a i).n = n) :
    Ways s (fun i => (a i).m) (w.x^11) := by
  refine ways_residue _ w.mRange (fun i hi => (h i hi).1.m) hq ?_
  intro i hi j hj
  obtain ⟨ai,qi,ni⟩ := h i hi
  obtain ⟨aj,qj,nj⟩ := h j hj
  rw [← qi]
  exact ai.m_dvd aj (qi.trans qj.symm) (ni.trans nj.symm)

theorem ways_n (w : Setting) (a : ι → Atom) {q m : ℤ} (hq : w.lower < (q:ℝ))
    (h : ∀ i ∈ s, Admits w (a i) ∧ (a i).q = q ∧ (a i).m = m) :
    Ways s (fun i => (a i).n) (w.x^11) := by
  refine ways_residue _ w.nRange (fun i hi => (h i hi).1.n) hq ?_
  intro i hi j hj
  obtain ⟨ai,qi,mi⟩ := h i hi
  obtain ⟨aj,qj,mj⟩ := h j hj
  rw [← qi]
  exact ai.n_dvd aj (qi.trans qj.symm) (mi.trans mj.symm)

end Amplification

end
end
end Complements
