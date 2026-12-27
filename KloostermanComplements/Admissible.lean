module

public import KloostermanComplements.ScaledBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Admissible ranges for the column and the modular inverse -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

/-- The published exponent. -/
def rho (r : ℕ) := 1/(7*4^r:ℝ)

theorem rho_eq (r : ℕ) : rho r = invOrder r/7 := by
  rw [rho,invOrder]
  ring

theorem rho_pos (r : ℕ) : 0 < rho r := by unfold rho; positivity

variable {r n : ℕ} {σ κ h b a w : ℝ}

namespace Scales

theorem make (hr : 0 < r) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ a) (hh : 0 ≤ h) (hs : 0 < σ)
    (hw : 0 ≤ w) (hn : w*n = h + σ/2)
    (he : σ+2*w+4*h ≤ κ) (hedge : b+1/12+2*a+a*invOrder r ≤ 1+h)
    (hgap : 2*w+2*h+σ ≤ a*invOrder r/2) :
    ∃ E : Scales r, E.n = n ∧ E.b = b ∧ E.h = h ∧ E.σ = σ ∧ E.κ = κ := by
  have H := mul_le_mul_of_nonneg_left (invOrder_le hr) (by linarith : 0 ≤ a)
  have hal : w+5*(w*n)+2*h+σ ≤ a/2 := by linarith
  exact ⟨⟨a,b,h,w,n,σ,κ,ha,ha',hb,hh,hw,hs,he,hedge,hgap,hal,by linarith⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem steps (hh : 0 ≤ h) (hs : 0 < σ) (hk : σ+4*h < κ)
    (hg : 2*h+σ < a*invOrder r/2) :
    ∃ (n : ℕ) (w : ℝ), 0 ≤ w ∧ w*n = h+σ/2 ∧
      σ+2*w+4*h ≤ κ ∧ 2*w+2*h+σ ≤ a*invOrder r/2 := by
  let m := min σ (min (κ - (σ+4*h)) (a*invOrder r/2 - (2*h+σ)))
  have hm : 0 < m := lt_min hs (lt_min (sub_pos.mpr hk) (sub_pos.mpr hg))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(h+σ/2)/m)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let w := (h+σ/2)/n
  have hw : w*n = h + σ/2 := div_mul_cancel₀ _ hn'.ne'
  have he : 2*w < m := by
    apply lt_of_mul_lt_mul_right _ hn'.le
    rw [mul_assoc,hw,mul_comm m]
    exact (div_lt_iff₀ hm).mp hn
  have h₁ := lt_min_iff.mp he
  have h₂ := lt_min_iff.mp h₁.2
  exact ⟨n,w,by unfold w; positivity,hw,by linarith [h₂.1],by linarith [h₂.2]⟩

theorem attainable (hr : 0 < r) (hb : 0 ≤ b) (hb' : b ≤ 1/12) (hh : 0 ≤ h)
    (hh' : h ≤ 1/12) (hs : 0 < σ) (hk : σ+4*h < κ)
    (hg : 2*(2+invOrder r)*(2*h+σ) < invOrder r*(11/12+h-b)) :
    ∃ E : Scales r, E.b = b ∧ E.h = h ∧ E.σ = σ ∧ E.κ = κ := by
  let a := (11/12+h-b)/(2+invOrder r)
  have hR := invOrder_pos r
  have hR' := invOrder_le hr
  have ha : 1/3 ≤ a := (le_div_iff₀ (by positivity : 0 < 2+invOrder r)).mpr (by linarith)
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2+invOrder r)).mpr (by linarith)
  have H : a*(2+invOrder r) = 11/12+h-b := div_mul_cancel₀ _ (by positivity)
  have hgap : 2*h+σ < a*invOrder r/2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2+invOrder r)
    linarith [congrArg (fun x : ℝ => x*invOrder r) H]
  obtain ⟨n,w,hw,hn,he,hgap'⟩ := steps hh hs hk hgap
  obtain ⟨E,_,he⟩ := make hr ha ha' (by linarith : b ≤ a) hh hs hw hn he
    (by linarith) hgap'
  exact ⟨E,he⟩

end Scales

end Plane

end
end
end Complements
