module

public import KloostermanComplements.BoxHull
public import KloostermanComplements.BoxJoin

/-! # The discrepancy on any subset of the dyad -/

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

variable {band : Band}

/-- Every subset of the dyad is allowed. Only the supported triples
need to satisfy the product condition. -/
theorem sifted_bound (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {Q : ℝ} {S I J K : Finset ℕ},
      low x B ≤ Q → Q ≤ x ^ (1/2 + band.radius) → S ⊆ moduli a Q →
      Factor x I → Factor x J → Factor x K → Interior x I J K →
      discrepancy a S I J K ≤ C * x / (log x)^A := by
  obtain ⟨C,hC,H⟩ := full_cost (band:=band) hGRH hF ha hA
  refine ⟨C,hC,?_⟩
  filter_upwards [H,window_eventually (band:=band) B,eventually_gt_atTop (1:ℝ)]
    with x h hw hx Q S I J K hlo hhi hS hI hJ hK hb
  have hx0 := zero_lt_one.trans hx
  have hxL := Real.log_pos hx
  have hn : 0 ≤ C*x/(log x)^A := by positivity
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simpa [discrepancy] using hn
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simpa [discrepancy] using hn
  rcases K.eq_empty_or_nonempty with rfl | hk
  · simpa [discrepancy] using hn
  obtain ⟨P,hp⟩ := hI.hull hx.le hi (hb.spread hj hk hx0)
  obtain ⟨T,ht⟩ := hJ.hull hx.le hj (hb.rotate.spread hk hi hx0)
  obtain ⟨Z,hz⟩ := hK.hull hx.le hk (hb.rotate.rotate.spread hi hj hx0)
  refine (discrepancy_sub hS I J K).trans ?_
  rw [hp.actual ht hz]
  exact h (hb.full hp ht hz) (hw Q hlo hhi)

end
end Complements.RoughBox
