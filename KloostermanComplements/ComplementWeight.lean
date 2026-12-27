module

public import KloostermanComplements.Preimage
public import KloostermanComplements.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The original weight and the product after an index-p substitution -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

structure Data (d r : ℕ) where
  D : ℤ
  k : ℤ
  w : Point → Point
  o : Point → Point
  l : Fin r → Point
  f : Fin r → ℤ → ℂ
  A : Residue d → ℂ
  coherent : Coherent d D w
  hf : small f
  ha : ∀ a, ‖A a‖ ≤ 1

variable {p d r : ℕ}

namespace Data
variable (F : Data d r)

def term (v : Point) :=
  F.A (red d v) * liftPhase F.k d (F.o v) v (F.w v) * factor F.l F.f v

theorem term_bound (v : Point) : ‖F.term v‖ ≤ 1 := by
  simp only [term,liftPhase,norm_mul,additive_norm,mul_one]
  exact unit_mul (F.ha _) (norm_nonneg _) (F.hf.factor_bound _ _)

def rows (B : Frame p) (i : Fin r) := B.pull (F.l i)

theorem rows_factor (B : Frame p) (x : Point) :
    factor (F.rows B) F.f x = factor F.l F.f (B.apply x) := by
  simp [factor,rows,B.dot_pull]

variable [NeZero d] [Fact p.Prime]

def periodic (b : ℤ) (B : Frame p) (v : Residue d) :=
  F.A (act (red d B.row₁,red d B.row₂) v) *
  ZMod.stdAddChar (((F.k*b:ℤ):ZMod d) * B.periodicOffset d F.w v)

omit [Fact p.Prime] in
theorem periodic_bound (b : ℤ) (B : Frame p) (v : Residue d) :
    ‖F.periodic b B v‖ ≤ 1 := by
  rw [periodic,norm_mul,AddChar.norm_apply,mul_one]
  exact F.ha _

def main (a b : ℤ) (B : Frame p) (x : Point) : ℂ :=
  F.periodic b B (red d x) *
    (B.twist F.D F.w (F.k*a:ℤ) x * factor (F.rows B) F.f x)

theorem main_bound (a b : ℤ) (B : Frame p) (x : Point) :
    ‖F.main a b B x‖ ≤ 1 := by
  simp only [main,norm_mul]
  exact unit_mul (F.periodic_bound _ _ _) (by positivity)
    (unit_mul (B.twist_bound _ _ _ _) (norm_nonneg _) (F.hf.factor_bound _ _))

def error (J T : ℝ) := 64*π*|((F.k*F.D:ℤ):ℝ)| * J^2/T^2

omit [NeZero d] in
theorem error_nonneg (J T : ℝ) : 0 ≤ F.error J T := by unfold error; positivity

theorem compare {a b : ℤ} {T J : ℝ} (he : a*d + b*p = (1:ℤ))
    {B : Frame p} {x : Point} (hx : primitive (B.apply x))
    (hf : B.Fits (2*J*√p)) (ho : Observed T (F.o (B.apply x)) (B.apply x)) (ht : 0 < T) :
    ‖F.term (B.apply x) - common p d F.k F.w x * F.main a b B x‖ ≤ F.error J T := by
  let v := B.apply x
  let h := liftPhase F.k d (F.o v) v (F.w v)
  let m := common p d F.k F.w x *
    ZMod.stdAddChar (((F.k*b:ℤ):ZMod d) * B.periodicOffset d F.w (red d x)) *
    B.twist F.D F.w (F.k*a:ℤ) x
  have hd : ‖h-m‖ ≤ F.error J T := B.phase_loss he F.coherent hx hf ho ht _
  have h₁ : F.term (B.apply x) - common p d F.k F.w x * F.main a b B x =
      (h-m) * (F.A (red d v) * factor F.l F.f v) := by
    unfold h m v term main periodic
    rw [F.rows_factor,B.red_apply]
    ring
  rw [h₁,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (unit_mul (F.ha _) (norm_nonneg _) (F.hf.factor_bound _ _))).trans hd

end Data

end Plane

end
end
end Complements
