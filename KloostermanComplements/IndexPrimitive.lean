module

public import KloostermanComplements.IndexBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitivity after an index-p substitution -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p : ℕ}

namespace Frame
variable (B : Frame p)

def dir : Residue p := if red p B.row₁ = 0 then red p B.row₂ else red p B.row₁

theorem dir_choice : B.dir = red p B.row₁ ∨ B.dir = red p B.row₂ := by
  unfold dir
  split <;> simp

theorem dir_ne [Fact p.Prime] : B.dir ≠ 0 := by
  unfold dir
  split
  · intro h
    rename_i hr
    have h₁ := congrArg Prod.fst hr
    have h₂ := congrArg Prod.fst h
    exact B.prim.red_ne (p := p) (Prod.ext h₁ h₂)
  · assumption

theorem det_row (l : Point) :
    det (red p (B.pull l)) B.dir = 0 := by
  have he : det (red p B.row₁) (red p B.row₂) = 0 := by rw [red_det,B.det_rows]; simp
  have ht : red p (B.pull l) =
      (l.1:ZMod p) • red p B.row₁ + (l.2:ZMod p) • red p B.row₂ := by
    ext <;> simp [pull,dot,red,row₁,row₂]
  have sum_det (x y z : Residue p) : det (x+y) z = det x z + det y z := by
    simp [det]; ring
  rw [ht,sum_det,det_multiple,det_multiple]
  rcases B.dir_choice with h|h
  · rw [h,det_self,det_swap,he]
    ring
  · rw [h,he,det_self]
    ring

theorem row₁_dir : det (red p B.row₁) B.dir = 0 := by
  rcases B.dir_choice with h|h
  · rw [h,det_self]
  · rw [h,red_det,B.det_rows]; simp

theorem row₂_dir : det (red p B.row₂) B.dir = 0 := by
  rcases B.dir_choice with h|h
  · rw [h,det_swap,red_det,B.det_rows]; simp
  · rw [h,det_self]

theorem proj_zero [Fact p.Prime] (x : Point) :
    project B.dir x = 0 ↔ red p (B.apply x) = 0 := by
  have h₁ : (red p (B.apply x)).1 = project (red p B.row₁) x := (red_dot _ _ _).symm
  have h₂ : (red p (B.apply x)).2 = project (red p B.row₂) x := (red_dot _ _ _).symm
  refine ⟨fun h => Prod.ext ?_ ?_,fun h => ?_⟩
  · obtain ⟨c,hc⟩ := proportional B.dir_ne
      ((det_swap B.dir (red p B.row₁)).trans (by rw [B.row₁_dir,neg_zero]))
    rw [h₁,hc]
    change dot (c • B.dir) (red p x) = 0
    change dot B.dir (red p x) = 0 at h
    simp [dot] at h ⊢
    linear_combination c*h
  · obtain ⟨c,hc⟩ := proportional B.dir_ne
      ((det_swap B.dir (red p B.row₂)).trans (by rw [B.row₂_dir,neg_zero]))
    rw [h₂,hc]
    change dot (c • B.dir) (red p x) = 0
    change dot B.dir (red p x) = 0 at h
    simp [dot] at h ⊢
    linear_combination c*h
  · rcases B.dir_choice with hd|hd
    · rw [hd,←h₁,h]; rfl
    · rw [hd,←h₂,h]; rfl

theorem primitive_of_apply {x : Point} (hx : primitive (B.apply x)) : primitive x := by
  obtain ⟨a,b,he⟩ := hx
  refine ⟨a*B.b.1+b*B.b.2,a*B.c.1+b*B.c.2,?_⟩
  simp only [apply,act,dot,row₁,row₂] at he
  linear_combination he

theorem apply_primitive [Fact p.Prime] {x : Point} (hx : primitive x)
    (hu : project B.dir x ≠ 0) : primitive (B.apply x) := by
  obtain ⟨v,hv⟩ := hx.complete 1
  let y := B.apply x
  have hg : y.1.gcd y.2 ∣ p := by
    refine Int.gcd_dvd_iff.mpr ⟨(B.apply v).2, -(B.apply v).1, ?_⟩
    rw [mul_neg, ← sub_eq_add_neg]
    change (p:ℤ) = det (B.apply x) (B.apply v)
    rw [B.det_apply,hv,mul_one]
  rw [primitive,Int.isCoprime_iff_gcd_eq_one]
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hg with h|h
  · exact h
  · exfalso
    refine hu ((B.proj_zero x).mpr ?_)
    apply Prod.ext
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd y.1 p).mpr (h ▸ Int.gcd_dvd_left y.1 y.2)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd y.2 p).mpr (h ▸ Int.gcd_dvd_right y.1 y.2)

theorem primitive_iff [Fact p.Prime] (x : Point) :
    primitive (B.apply x) ↔ primitive x ∧ project B.dir x ≠ 0 :=
  ⟨fun h => ⟨B.primitive_of_apply h, fun he => h.red_ne ((B.proj_zero x).mp he)⟩,
    fun h => B.apply_primitive h.1 h.2⟩

theorem perp_mem (l : Point) :
    perp l ∈ B.key ↔ project (red p l) B.b = 0 := by
  change det (red p B.b) (red p (perp l)) = 0 ↔ _
  rw [red_det,project,red_dot]
  simp [perp,det,dot,mul_comm]

theorem aligned [Fact p.Prime] {v : Residue p} (hv : det B.dir v ≠ 0)
    {r : ℕ} {l : Fin r → Point} (hl : ∀ i, perp (l i) ∉ B.key) :
    Aligned B.dir v (fun i => B.pull (l i)) := by
  intro i
  refine ⟨B.det_row _,?_⟩
  have hn : red p (B.pull (l i)) ≠ 0 := by
    intro he
    apply hl i
    rw [B.perp_mem, project,red_dot]
    exact congrArg Prod.fst he
  obtain ⟨c,hc⟩ := proportional B.dir_ne
    ((det_swap B.dir (red p (B.pull (l i)))).trans (by rw [B.det_row,neg_zero]))
  have hcn : c ≠ 0 := by rintro rfl; exact hn (hc.trans (zero_smul _ _))
  rw [hc,det_multiple]
  exact mul_ne_zero hcn hv

end Frame

end Plane

end
end
end Complements
