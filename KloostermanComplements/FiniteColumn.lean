module

public import KloostermanComplements.CombinedCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite column estimate for a transformed quadruple and arbitrary faces -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def uniformModes (C : ℝ) : Prop :=
    ∀ {Y S L R : ℝ} {d T : ℕ} [NeZero d] {D : ℤ},
    1 ≤ Y → S ≤ 2*(Y^(rho 4/16)*Y) → Y/Y^(rho 4/16) ≤ L →
    R ≤ Y^(1/12:ℝ) → (d:ℝ) ≤ Y^(1/12:ℝ) → D ≠ 0 →
    (T:ℝ)*|(D:ℝ)| ≤ Y^(2-5*rho 4/2) →
    controls S L R (C * Y^(2-rho 4)) T d D

theorem exists_uniform : ∃ C : ℝ, 0 < C ∧ uniformModes C := nonzero_uniform

structure Input [Fact p.Prime] (Y H U : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) : Prop where
  scales : Scales Y H U
  modulus : (d:ℝ) ≤ H
  det_ne : D ≠ 0
  det_le : |(D:ℝ)| ≤ H
  prime_lower : Y/H ≤ p
  prime_upper : (p:ℝ) ≤ H*Y
  polyhedron : ∀ f ∈ F, Face.low H f
  coeff : unit g
  support : confined (Y/(2*H)) (H*Y) F Q D g
  heights : Heights Q H
  uniformity : gowersNorm 3 (Q.f 0) ≤ 1/U^32

variable {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p}

namespace Input
variable [Fact p.Prime] (a : Input Y H U F Q D g)
include a

theorem divisor_le : (D.natAbs:ℝ) ≤ H := by
  have he : (D.natAbs:ℝ) = |(D:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]; exact a.det_le

variable [NeZero d]

theorem tier (hh : h ∈ D.natAbs.divisors) : Tier Y H U h d :=
  ⟨a.scales,(Nat.cast_le.mpr (Nat.le_of_dvd (by have := a.det_ne;omega)
    (Nat.mem_divisors.mp hh).1)).trans a.divisor_le,a.modulus,
    by exact_mod_cast Nat.pos_of_mem_divisors hh,by exact_mod_cast NeZero.pos d⟩

theorem part_bound (hc : 0 < C) (hc' : uniformModes C)
    (hv : 1 ≤ V) (hf : Sampling.Arc.fee p ≤ V) (hm : overhead (limit Y) ≤ V)
    (hh : h ∈ D.natAbs.divisors) :
    ‖∑ v ∈ visible (square (H*Y/h)), partValue (H*Y) F Q D g h v‖ ≤
      coefficient C F.card*reserve V F.card*rate Y U := by
  have b := a.tier hh
  have hU := b.upos
  have hY := b.ypos
  have hH := b.hpositive
  let _ : NeZero ⌈U^192⌉₊ := ⟨b.sample_min.ne'⟩
  have hT := Nat.le_ceil (U^192)
  obtain ⟨hne,hD⟩ := det_quotient hh
  have hD' := hD.trans a.det_le
  have hd : (d:ℝ) ≤ Y^(1/12:ℝ) :=
    a.modulus.trans ((le_self_pow₀ b.hone (by decide : 3 ≠ (0:ℕ))).trans b.observation)
  have he := hc' b.base b.square_fits b.separated_enough b.observation hd hne (b.frequency hD')
  refine le_trans ?_ (b.total hc F.card hv a.prime_upper hf hm a.uniformity hT b.sample_max)
  exact split_bound hh a.support a.coeff a.polyhedron rfl rfl he (by positivity)
    (a.heights.proper b a.prime_lower) b.square_lower b.separation_pos b.span_size
    b.face_height (by positivity) b.support_height (b.band_width hD') (by positivity)
    b.split_point (b.enough_labels hT) (b.labels_fit _).le b.covers

theorem finite (hc : 0 < C) (hc' : uniformModes C)
    (hv : 1 ≤ V) (hf : Sampling.Arc.fee p ≤ V) (hm : overhead (limit Y) ≤ V)
    (ht : (D.natAbs.divisors.card:ℝ) ≤ V) (hj : F.card ≤ J) :
    ‖columnSum (H*Y) F Q D g‖ ≤ coefficient C J * V^(J+15) * rate Y U := by
  have hframe := column_sum_bound a.det_ne (fun i hi => a.part_bound hc hc' hv hf hm hi)
  have hrate := rate_nonneg a.scales.upos Y
  have hV := zero_lt_one.trans_le hv
  have hp := coefficient_pos hc F.card
  have hr := zero_lt_one.trans_le (reserve_one hv F.card)
  refine hframe.trans ?_
  calc
    _ ≤ V*(coefficient C J * reserve V J * rate Y U) := by
      exact mul_le_mul ht (mul_le_mul_of_nonneg_right
        (mul_le_mul (coefficient_mono hc hj) (reserve_mono hv hj) hr.le
          (coefficient_pos hc _).le) hrate) (by positivity) hV.le
    _ = _ := by unfold reserve;rw [show J+15=J+14+1 by omega,pow_succ];ring

end Input

end Columns

end Plane

end
end
end Complements
