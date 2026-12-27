module

public import KloostermanComplements.ColumnLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 3.1 with the published and improved savings -/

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

def length (v : Point) := √((dot v v:ℤ):ℝ)

theorem euclidean (v : Point) : size v ≤ length v ∧ length v ≤ 2*size v := by
  have hh := size_nonneg v
  refine ⟨?_,?_⟩
  · exact (Real.sqrt_sq hh).symm.le.trans (Real.sqrt_le_sqrt (size_sq_le v))
  · have he := (le_abs_self _).trans (dot_bound (le_refl (size v)) (le_refl (size v)))
    exact (Real.sqrt_le_sqrt (he.trans (by nlinarith [sq_nonneg (size v)] :
      2*size v*size v ≤ (2*size v)^2))).trans_eq (Real.sqrt_sq (by positivity))

variable {F : Finset Face} {g : Residue d → Residue d → ℂ} {G : Forms p}

def mask (F : Finset Face) (g : Residue d → Residue d → ℂ) (v w : Point) :=
  if inside F v w then g (red d v) (red d w) else 0

def lengths (Y H : ℝ) (F : Finset Face) (g : Residue d → Residue d → ℂ) :=
  ∀ v w, mask F g v w ≠ 0 → Y/H ≤ length v ∧ length v ≤ H*Y ∧ length w ≤ H*Y

theorem lengths.confined (hl : lengths Y H F g) (G : Forms p) (D : ℤ) :
    Columns.confined (Y/(2*H)) (H*Y) F G.quad D g := by
  intro v w _ hn
  have hm : mask F g v w ≠ 0 := by
    intro he
    apply hn
    unfold originalValue
    unfold mask at he
    split at he <;> simp_all
  obtain ⟨ha,hb,hc⟩ := hl v w hm
  refine ⟨?_,(euclidean v).1.trans hb,(euclidean w).1.trans hc⟩
  rw [mul_comm (2:ℝ),← div_div,div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  exact ha.trans (euclidean v).2

def sumFour (N : ℝ) (F : Finset Face) (G : Forms p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :=
  ∑ v ∈ square N, ∑ w ∈ square N with det v w = D,
    mask F g v w * ∏ i, readCentered (G.f i) (G.evaluate i v)

theorem sumFour_eq (N : ℝ) (F : Finset Face) (G : Forms p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) :
    sumFour N F G D g = columnSum N F G.quad D g := by
  unfold columnSum inner sumFour
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [originalValue,mask,G.eval_eq]
  split <;> simp

/-- Uniform in the height, modulus, determinant, prime, half-spaces, four
rational forms and five weights. The lengths hypothesis ensures that both
squares contain all the nonzero terms. -/
def FourBound (c σ : ℝ) (J : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (Y H : ℝ) (d p : ℕ) [NeZero d] [Fact p.Prime] (D : ℤ)
    (F : Finset Face) (G : Forms p) (g : Residue d → Residue d → ℂ),
    1 ≤ Y → 2 ≤ H → H ≤ Y^(c/16) → (d:ℝ) ≤ H → D ≠ 0 → |(D:ℝ)| ≤ H →
    Y/H ≤ p → (p:ℝ) ≤ H*Y → F.card ≤ J → (∀ f ∈ F, Face.low H f) →
    unit g → lengths Y H F g → G.axes H → gowersNorm 3 (G.f 0) ≤ Y^(-c) →
    ‖sumFour (H*Y) F G D g‖ ≤ C * Y^(2-σ)

theorem lemma_3_1_stronger (hc : 0 < c) (hc' : c ≤ rho 4/16) (J : ℕ)
    (he : 0 < ε) : FourBound c (7*c/32-ε) J := by
  obtain ⟨C,hC,H⟩ := finite_uniform J he
  refine ⟨C,hC,?_⟩
  intro Y H₁ d p _ _ D F G g hy hh hu hd hn hD hp hp' hj hf hg hl ha hw
  have hy' := zero_lt_one.trans_le hy
  rw [weight_eq hy' c] at hw
  have h : Input Y H₁ (Y^(c/32)) F G.quad D g :=
    ⟨scales_of_power hc hc' hy hh hu,hd,hn,hD,hp,hp',hf,hg,hl.confined G D,G.heights ha,hw⟩
  rw [sumFour_eq]
  refine (H h hj).trans_eq ?_
  rw [rate_eq hy',mul_assoc,← Real.rpow_add hy']
  congr 2
  ring

/-- The published saving even without the subpower loss at fixed c. -/
theorem lemma_3_1 (hc : 0 < c) (hc' : c ≤ rho 4/16) (J : ℕ) :
    FourBound c (c/16) J := by
  rw [show c/16 = 7*c/32-5*c/32 by ring]
  exact lemma_3_1_stronger hc hc' J (by positivity)

end Columns

end Plane

end
end
end Complements
