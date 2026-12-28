module

public import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleDomain
public import KloostermanComplements.PrimeUnit

/-! # The dyadic range of moduli -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

def moduli (a : ℤ) (Q : ℝ) :=
  (dyadicIoc Q).filter (fun q => q.Coprime a.natAbs)

lemma sum_one (a : ℤ) (Q : ℝ) (F : ℕ → ℂ) :
    (∑ q₁ ∈ (firstDyad 1).filter (fun q₁ => q₁.Coprime a.natAbs),
       ∑ q₂ ∈ moduli a Q, ‖F (q₁*q₂)‖) = ∑ q ∈ moduli a Q, ‖F q‖ := by
  simp [firstDyad,sum_filter]

/-- Lower endpoint of the range in Section 12. -/
def low (x B : ℝ) := Real.sqrt x / (2 * (log x) ^ B)

-- The width can be chosen independently for each application.
variable {band : Band}

structure Window (band : Band) (x Q : ℝ) : Prop where
  wide : @Wide band x band.radius 1 Q
  low : x ^ ((1 : ℝ)/2 - internalEps band.radius / 2) ≤ 1 * Q
  cover : 2 * Q ≤ x ^ ((501 : ℝ)/1000)

lemma Window.subset (hw : Window band x Q) (a : ℤ) :
    moduli a Q ⊆ FixedPrime.classes a (x ^ ((501 : ℝ)/1000)) := by
  intro q hq
  obtain ⟨hq,hqa⟩ := mem_filter.mp hq
  obtain ⟨hql,hqu⟩ := mem_Ioc.mp hq
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hql),
      hqu.trans (Nat.floor_mono hw.cover)⟩,hqa⟩

lemma window_eventually (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, low x B ≤ Q → Q ≤ x ^ (1/2 + band.radius) →
      Window band x Q := by
  have hp := band.pos
  have hs := band.small
  set e := internalEps band.radius
  have he : 0 < e := by unfold e internalEps; positivity
  have he' : e ≤ 1 / 10000 := min_le_right _ _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    FixedPrime.log_cost B (by positivity : 0 < e/4),
    (tendsto_rpow_atTop (by positivity : 0 < e/4)).eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2000)).eventually_ge_atTop (2:ℝ)]
    with x hx hlog h2 h2' Q hl hu
  have hx0 := zero_lt_one.trans hx
  have hx' := Real.log_pos hx
  have hlo : x ^ ((1:ℝ)/2 - e / 2) ≤ Q := by
    refine le_trans ?_ hl
    unfold low
    rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow]
    calc
      _ ≤ x ^ ((1:ℝ)/2 - e / 2) * (x ^ (e/4) * x ^ (e/4)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
        congr 1
        ring
  have hQ : 1 ≤ Q := (Real.one_le_rpow hx.le (by linarith only [he'] :
      (0:ℝ) ≤ 1/2-e/2)).trans hlo
  have hQ0 := zero_lt_one.trans_le hQ
  refine ⟨⟨le_rfl,hQ,rfl,⟨le_rfl,hu⟩,?_⟩,by simpa only [one_mul] using hlo,?_⟩
  · rw [one_pow,one_mul]
    calc
      _ ≤ (x ^ ((1:ℝ)/2 + band.radius)) ^ (19:ℕ) := by gcongr
      _ = x ^ (((1:ℝ)/2 + band.radius)*19) := by
        rw [← Real.rpow_mul_natCast hx0.le,Nat.cast_ofNat]
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith only [hs])
  · calc
      _ ≤ x ^ ((1:ℝ)/2000) * x ^ (1/2 + band.radius) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hs])

end
end Complements.RoughBox
