module

public import KloostermanComplements.SquareHarmonics
public import BilinearSampling.ArcSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying harmonic estimates to congruences and intervals -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open Sampling.Arc

variable {q : ℕ} {s : Finset Point} {F : Point → ℂ} {B : ℝ}

theorem Tests.plain (h : Tests s F B) : ‖∑ x ∈ s, F x‖ ≤ B := by
  simpa [wave,additive_zero] using h 0

theorem Tests.nonneg (h : Tests s F B) : 0 ≤ B := (norm_nonneg _).trans h.plain

theorem Tests.mono {C : ℝ} (h : Tests s F B) (hc : B ≤ C) : Tests s F C :=
  fun t => (h t).trans hc

theorem Tests.on_filter (h : Tests s F B) (P : Point → Prop) [DecidablePred P]
    {ι : Type*} [Fintype ι] (c : ι → ℂ) (z : ι → ℝ × ℝ)
    (he : ∀ x ∈ s, (if P x then (1:ℂ) else 0) = ∑ i, c i * wave (z i) x) :
    Tests (s.filter P) F ((∑ i, ‖c i‖)*B) := by
  intro t
  have H (x : Point) (hx : x ∈ s) :
      (if P x then wave t x * F x else 0) = ∑ i, c i * (wave (z i+t) x * F x) := by
    calc
      _ = (if P x then (1:ℂ) else 0) * (wave t x * F x) := by split <;> simp
      _ = _ := by
        rw [he x hx,sum_mul]
        simp only [wave_add,mul_assoc]
  rw [sum_filter,sum_congr rfl H,sum_comm,sum_mul]
  simp_rw [← mul_sum]
  exact (norm_sum_le _ _).trans <| sum_le_sum fun i _ =>
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

variable [NeZero q]

def frequency (u : Point) (j : ZMod q) : ℝ × ℝ :=
  (-((j.val:ℝ)/q)*u.1,-((j.val:ℝ)/q)*u.2)

theorem mode_wave (u x : Point) (j : ZMod q) :
    mode j (dot u x:ℤ) = wave (frequency u j) x := by
  have he : -(j*((dot u x:ℤ):ZMod q)) = ((-((j.val:ℤ)*dot u x):ℤ):ZMod q) := by simp
  rw [mode,he,additive_iff_char,wave,frequency]
  simp only [dot]
  push_cast
  congr 1
  ring

theorem Tests.modular (h : Tests s F B) (u : Point) (a : ZMod q) :
    Tests (s.filter fun x => ((dot u x:ℤ):ZMod q) = a) F B := by
  let c (j : ZMod q) := (q:ℂ)⁻¹ * ZMod.stdAddChar (j*a)
  have he (x : Point) (_ : x ∈ s) :
      (if ((dot u x:ℤ):ZMod q) = a then (1:ℂ) else 0) =
        ∑ j : ZMod q, c j * wave (frequency u j) x := by
    have H (j : ZMod q) : c j * wave (frequency u j) x =
        (q:ℂ)⁻¹ * ZMod.stdAddChar (j*(a-((dot u x:ℤ):ZMod q))) := by
      rw [← mode_wave,mode,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,← mul_assoc]
    simp_rw [H]
    rw [← mul_sum,FreeNumerator.char_orthogonal]
    have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
    by_cases h : ((dot u x:ℤ):ZMod q) = a
    · simp [h,hq]
    simp [sub_eq_zero,h,Ne.symm h]
  have hc : ∑ j, ‖c j‖ = 1 := by
    simp [c,AddChar.norm_apply,ZMod.card,NeZero.ne q]
  simpa only [hc,one_mul] using h.on_filter (fun x => ((dot u x:ℤ):ZMod q) = a) c (frequency u) he

theorem match_interval {a x : ℤ} {l : ℕ} (h₁ : a ≤ x) (h₂ : x < a+q) (hl : l ≤ q) :
    count (a:ZMod q) l (x:ZMod q) = if x < a+l then 1 else 0 := by
  rw [count_sum]
  have he (y : ℤ) (hy : y ∈ block a l) : embed q y = (x:ZMod q) ↔ y = x := by
    refine ⟨fun h => ?_,by rintro rfl; rfl⟩
    rw [embed_int,ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨_,_⟩ := mem_block.mp hy
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega))).symm
  trans ∑ y ∈ block a l, if y = x then (1:ℂ) else 0
  · exact sum_congr rfl fun y hy => if_congr (he y hy) rfl rfl
  simp [mem_block,h₁]

theorem Tests.below (h : Tests s F B) {u : Point} {a : ℤ}
    (hu : ∀ x ∈ s, a ≤ dot u x ∧ dot u x < a+q) (m : ℤ) :
    Tests (s.filter (fun x => dot u x < m)) F (Sampling.Arc.fee q * B) := by
  let l := min (m-a).toNat q
  have hl : l ≤ q := min_le_right _ _
  have he (x : Point) (hx : x ∈ s) :
      (if dot u x < m then (1:ℂ) else 0) =
        ∑ j : ZMod q, coef (a:ZMod q) l j * wave (frequency u j) x := by
    obtain ⟨h₁,h₂⟩ := hu x hx
    simp_rw [← mode_wave]
    rw [← inversion,match_interval h₁ h₂ hl]
    exact if_congr (by unfold l;omega) rfl rfl
  exact (h.on_filter _ _ _ he).mono (mul_le_mul_of_nonneg_right (mass _ hl) h.nonneg)

omit [NeZero q] in
theorem Tests.narrow (h : Tests s F B) {u : Point} {M : ℕ}
    (hu : ∀ x ∈ s, |dot u x| ≤ (M:ℤ)) (m : ℤ) :
    Tests (s.filter (fun x => dot u x < m)) F (Sampling.Arc.fee (2*M+1) * B) := by
  exact h.below (a := -(M:ℤ)) (fun x hx => by obtain ⟨_,_⟩ := abs_le.mp (hu x hx); omega) m

end Columns

end Plane

end
end
end Complements
