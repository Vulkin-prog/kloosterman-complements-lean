module

public import KloostermanComplements.BoxIncrement
public import KloostermanComplements.BoxShort

/-! # Discarding one crossing term and handling a short side -/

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

structure Eligible (g : ℕ → ℂ) : Prop where
  size : Mild 1 g
  one : g 1 = 1

lemma original_ok (x : ℝ) : Eligible (original x) :=
  ⟨(mild_one (initial_bound _)).mono (by decide),initial_one _⟩

lemma middle_ok (hx : 16 ≤ x) : Eligible (middle x) :=
  ⟨(mild_one (initial_bound _)).lifted (coeff_bound x) _,middle_one hx⟩

variable {band : Band}

lemma increment_cost (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {Q : ℝ} {g h : ℕ → ℂ},
      Box x P T Z → Window band x Q → ¬ Short x P → Eligible g → Eligible h →
      total a (moduli a Q) P.set T.set Z.set (middle x - original x) g h ≤
        C * x / (log x)^A := by
  obtain ⟨C,hC,hc⟩ := single_cost (band:=band) hGRH hF ha hA
  obtain ⟨D,hD,hd⟩ := dyad_cost (band:=band) hGRH hF ha hA
  refine ⟨C+2*D,by positivity,?_⟩
  filter_upwards [hc,hd,eventually_ge_atTop (16:ℝ)] with x hu hv hx P T Z Q g h hb hw hf hg hh
  have hx0 : 0 < x := by linarith
  have hxL := Real.log_pos (show 1 < x by linarith)
  have hn : 0 ≤ C*x/(log x)^A := by positivity
  have hn' : 0 ≤ D*x/(log x)^A := by positivity
  rcases hb.left.shape with rfl | hl
  · have h0 : ∀ i ∈ pad.set, (middle x - original x) i = 0 := by
      intro i hi
      rw [pad_set,mem_singleton] at hi
      subst i
      rw [Pi.sub_apply,middle_one hx,(original_ok x).one,sub_self]
    rw [total_zero_first h0]
    positivity
  by_cases hl' : T.Live x ∨ Z.Live x
  · have hlarge : x ^ ((33:ℝ)/200) ≤ P.scale := le_of_not_ge (fun h => hf ⟨hl,h⟩)
    have hγ := joined_bound T Z hg.size hh.size
    have h₁ := hv hb hl hw (.inl rfl) hlarge hγ
    have h₂ := hv hb hl hw (.inr rfl) hlarge hγ
    refine (dyad_bound hb.mid hb.right hl').trans ((add_le_add h₁ h₂).trans ?_)
    rw [add_mul,add_div,mul_assoc 2,mul_div_assoc 2,two_mul]
    exact le_add_of_nonneg_left hn
  · rcases hb.mid.shape with rfl | ht
    · rcases hb.right.shape with rfl | hz
      · refine (hu hb hw hg.one hh.one).trans ?_
        rw [add_mul,add_div]
        exact le_add_of_nonneg_right (by positivity)
      · exact (hl' (.inr hz)).elim
    · exact (hl' (.inl ht)).elim

lemma direct_cost (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {Q : ℝ},
      Box x P T Z → Window band x Q → Short x P →
      total a (moduli a Q) P.set T.set Z.set (original x) (original x) (original x) ≤
        C * x / (log x)^A := by
  obtain ⟨C,hC,hc⟩ := short_cost (band:=band) hGRH hF ha hA
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop (16:ℝ)] with x hv hx P T Z Q hb hw hf
  have hγ := joined_bound T Z (original_ok x).size (original_ok x).size
  have h₁ := hv hb hf hw (.inl rfl) hγ
  have h₂ := hv hb hf hw (.inr rfl) hγ
  refine (dyad_bound hb.mid hb.right (hb.many hx hf.2)).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end
end Complements.RoughBox
