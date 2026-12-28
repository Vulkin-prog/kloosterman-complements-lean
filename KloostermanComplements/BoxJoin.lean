module

public import KloostermanComplements.BoxWide
public import KloostermanComplements.BoxModel

/-! # The three sifted factors without an upper bound on one side -/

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

/-- Every length ratio is allowed. The condition on the product is the
one used to select the interior boxes of Section 12. -/
theorem full_cost (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {Q : ℝ},
      Box x P T Z → Window band x Q →
      total a (moduli a Q) P.set T.set Z.set (original x) (original x) (original x) ≤
        C * x / (log x)^A := by
  obtain ⟨C,hC,hc⟩ := direct_cost (band:=band) hGRH hF ha hA
  obtain ⟨D,hD,hd⟩ := increment_cost (band:=band) hGRH hF ha hA
  obtain ⟨F,hF',hf⟩ := middle_bound a hA
  refine ⟨max C (3*D+F),hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hc,hd,hf,eventually_ge_atTop (16:ℝ)] with x hu hv hm hx P T Z Q hb hw
  have hx0 : 0 < x := by linarith
  have hxL := Real.log_pos (show 1 < x by linarith)
  have hc' : C*x/(log x)^A ≤ max C (3*D+F)*x/(log x)^A := by
    gcongr; exact le_max_left _ _
  by_cases hp : Short x P
  · exact (hu hb hw hp).trans hc'
  by_cases ht : Short x T
  · rw [total_rotate]
    exact (hu hb.rotate hw ht).trans hc'
  by_cases hz : Short x Z
  · rw [total_rotate,total_rotate (I:=T.set)]
    exact (hu hb.rotate.rotate hw hz).trans hc'
  have h₁ := hv hb hw hp (original_ok x) (original_ok x)
  have h₂ := hv hb.rotate hw ht (original_ok x) (middle_ok hx)
  have h₃ := hv hb.rotate.rotate hw hz (middle_ok hx) (middle_ok hx)
  have h₄ := hm hb hw.wide.2.1 hw.cover
  refine (replace_three (f':=middle x) (g':=middle x) (h':=middle x)).trans
    ((add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_)
  refine (le_of_eq ?_ : _ ≤ (3*D+F)*x/(log x)^A).trans ?_
  · ring
  · gcongr; exact le_max_right _ _

end
end Complements.RoughBox
