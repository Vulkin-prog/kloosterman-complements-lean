module

public import KloostermanComplements.BoxRanges
public import KloostermanComplements.BoxBuchstab
public import KloostermanComplements.BoxWindow
public import Conjectures.RoughSingle
public import Conjectures.RoughAuxiliary

/-! # Cost of changing the sifting limit on one side -/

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

variable {P T Z : Side} {M : ℝ}

lemma sieve_min (hx : 16 ≤ x) : 1 ≤ bpY x :=
  Real.one_le_rpow (by linarith) (by norm_num)

lemma single_expand (hz : z0Param x ≤ bpZ x) (hy : 1 ≤ bpY x)
    (hg : g 1 = 1) (hh : h 1 = 1) :
    vol a q P.set pad.set pad.set (middle x - original x) g h =
      crossing x P.lo P.hi 1 (apWeightC a q) := by
  rw [← buchstab hz hy]
  simp only [vol,pad_set,sum_singleton,hg,hh,one_mul,mul_one]
  rfl

lemma folded_expand (hz : z0Param x ≤ bpZ x) (hy : 1 ≤ bpY x) :
    folded a q P.set (middle x - original x) γ M =
      ∑ u ∈ Icc (⌊M⌋₊+1) ⌊2*M⌋₊, crossing x P.lo P.hi (γ u)
        (fun i => apWeightC a q (u*i)) := by
  rw [icc_oc]
  exact sum_congr rfl fun u _ => buchstab hz hy P.lo P.hi (γ u) (fun i => apWeightC a q (u*i))

-- The two estimates hold for each admissible band.
variable {band : Band}

lemma single_cost (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P : Side} {Q : ℝ} {g h : ℕ → ℂ},
      Box x P pad pad → Window band x Q → g 1 = 1 → h 1 = 1 →
      total a (moduli a Q) P.set pad.set pad.set (middle x - original x) g h ≤
        C * x / (log x)^A := by
  obtain ⟨C,hC,x₀,h₀,H⟩ := bp_vterm_r0_le (band:=band) hGRH hF ha band.pos hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop x₀,sieve_bounds] with x hx hs P Q g h hb hw hg hh
  have hc := H x 1 Q (P.lo+1) P.hi hx hw.wide hw.low hb.single.1 hb.single.2
  dsimp only at hc
  rw [first_one (band:=band),sum_filter,sum_singleton,ite_eq_left_iff.mpr (by simp)] at hc
  unfold total
  simp only [single_expand hs.2.1 (sieve_min (h₀.trans hx)) hg hh,crossing,one_mul]
  simpa only [one_mul] using! hc

lemma dyad_cost (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {M Q : ℝ} {γ : ℕ → ℂ},
      Box x P T Z → P.Live x → Window band x Q → Adjacent T Z M →
      x ^ ((33:ℝ)/200) ≤ P.scale → DivisorBounded 3 γ →
      dyad_sum a (moduli a Q) P.set (middle x - original x) γ M ≤ C*x/(log x)^A := by
  obtain ⟨C,hC,x₀,h₀,H⟩ := bp_vterm_ge1_le (band:=band) hGRH hF ha band.pos hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop x₀,sieve_bounds] with x hx hs P T Z M Q γ hb hl hw hm hlarge hγ
  obtain ⟨h1,h2,h3⟩ := hb.group hm
  have hc := H x 1 Q M P.scale (⌊M⌋₊+1) ⌊2*M⌋₊ (P.lo+1) P.hi γ hx hw.wide hw.low
    h1 (hb.group_bound hm (h₀.trans hx) hlarge) hb.left.one (by linarith) h3
    (Nat.lt_succ_self _) le_rfl (Nat.lt_succ_of_le hl.dyad) hl.upper hγ
  dsimp only at hc
  rw [first_one (band:=band),sum_filter,sum_singleton,ite_eq_left_iff.mpr (by simp)] at hc
  unfold dyad_sum
  simp only [folded_expand hs.2.1 (sieve_min (h₀.trans hx))]
  simpa only [one_mul] using! hc

end
end Complements.RoughBox
