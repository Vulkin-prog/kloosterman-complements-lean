module

public import KloostermanComplements.FixedContent
public import KloostermanComplements.SeparatedPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Grouping the full determinant sum by the positive content of its first column -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {d p h : ℕ} {D : ℤ} {β : Residue d} {g : Residue d → Residue d → ℂ}
  {F : Finset Face} {v w : Point} {Q : Quad p} {N : ℝ}

theorem content_multiple (h : ℕ) (v : Point) :
    content ((h:ℤ) • v) = h*content v := by
  simp only [content,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Int.gcd_mul_left,Int.natAbs_natCast]

theorem primitive_iff_content : primitive v ↔ content v = 1 := Int.isCoprime_iff_gcd_eq_one

theorem content_divides (hd : det v w = D) : content v ∣ D.natAbs := by
  obtain ⟨x,hx⟩ := divides_split (x := v) (dvd_refl (content v))
  rw [← Int.natCast_dvd]
  exact ⟨det x w,by rw [← det_multiple,hx,hd]⟩

theorem content_class (hh : 0 < h) (G : Point → ℂ) (N : ℝ) :
    ∑ v ∈ square N with content v = h, G v =
    ∑ v ∈ visible (square (N/h)), G ((h:ℤ) • v) := by
  have hp : (0:ℝ) < h := by positivity
  have hn : (h:ℤ) ≠ 0 := by positivity
  symm
  refine sum_bij (fun v _ => (h:ℤ) • v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hx,hp'⟩ := mem_visible.mp hx
    apply mem_filter.mpr
    rw [content_multiple,primitive_iff_content.mp hp',mul_one,← size_le,size_multiple]
    exact ⟨(le_div_iff₀' hp).mp (size_le.mpr hx),rfl⟩
  · intro x _ y _ he
    exact Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst he))
      (mul_left_cancel₀ hn (congrArg Prod.snd he))
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨y,rfl⟩ := divides_split (dvd_of_eq he.symm)
    rw [content_multiple] at he
    rw [← size_le,size_multiple] at hx
    exact ⟨y,mem_visible.mpr ⟨size_le.mp ((le_div_iff₀' hp).mpr hx),
      primitive_iff_content.mpr (Nat.eq_of_mul_eq_mul_left hh (he.trans (mul_one h).symm))⟩,rfl⟩

def rescale (g : Residue d → Residue d → ℂ) (h : ℕ) (a b : Residue d) :=
  g ((h:ZMod d) • a) b

theorem unit.rescale_le (hg : unit g) (h : ℕ) : unit (rescale g h) :=
  fun _ _ => hg _ _

def originalValue (F : Finset Face) (Q : Quad p) (g : Residue d → Residue d → ℂ)
    (v w : Point) :=
  if inside F v w then g (red d v) (red d w) * Q.weight v else 0

def inner (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (v : Point) :=
  ∑ w ∈ square N with det v w = D, originalValue F Q g v w

def columnSum (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∑ v ∈ square N, inner N F Q D g v

def partValue (N : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) (h : ℕ) :=
  sectionValue N F (Q.multiple h) (D/(h:ℤ)) (rescale g h) h

theorem scale_value :
    originalValue F Q g ((h:ℤ) • v) w =
      pairValue F (Q.multiple h) (rescale g h) h v w := by
  simp only [originalValue,pairValue,red_zsmul,Int.cast_natCast,rescale,Quad.multiple_eq]

theorem scale_det (hh : h ∈ D.natAbs.divisors) :
    det ((h:ℤ) • v) w = D ↔ det v w = D/(h:ℤ) := by
  have hn : (h:ℤ) ≠ 0 := by have := Nat.pos_of_mem_divisors hh;positivity
  have he := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.mem_divisors.mp hh).1)
  rw [det_multiple]
  exact ⟨fun h => mul_left_cancel₀ hn (h.trans he.symm),fun h => by rw [h,he]⟩

theorem inner_part (hh : h ∈ D.natAbs.divisors) :
    inner N F Q D g ((h:ℤ) • v) = partValue N F Q D g h v := by
  simp only [inner,partValue,sectionValue,scale_det hh,scale_value]

theorem column_split (hD : D ≠ 0) :
    columnSum N F Q D g =
    ∑ h ∈ D.natAbs.divisors, ∑ v ∈ visible (square (N/h)), partValue N F Q D g h v := by
  let G := inner N F Q D g
  have he (v : Point) (_ : v ∈ square N) (hn : G v ≠ 0) : content v ∈ D.natAbs.divisors := by
    obtain ⟨w,hw,_⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact Nat.mem_divisors.mpr ⟨content_divides (mem_filter.mp hw).2,by omega⟩
  calc
    _ = ∑ h ∈ D.natAbs.divisors, ∑ v ∈ square N with content v = h, G v := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      by_cases hh : G v = 0
      · change G v = _
        simp [hh]
      change G v = _
      simp [he v hv hh]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      rw [content_class (Nat.pos_of_mem_divisors hi)]
      exact sum_congr rfl fun _ _ => inner_part hi

end Columns

end Plane

end
end
end Complements
