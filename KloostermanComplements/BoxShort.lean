module

public import KloostermanComplements.BoxRanges
public import KloostermanComplements.BoxBuchstab
public import KloostermanComplements.BoxWindow

/-! # Short sifted sides consist only of primes -/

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

def picked (x : ℝ) (P : Side) (i : ℕ) : ℂ :=
  if i ∈ Icc (P.lo+1) P.hi then
    (if i.Prime ∧ z0Param x < (i:ℝ) then 1 else 0) else 0

def Short (x : ℝ) (P : Side) : Prop := P.Live x ∧ P.scale ≤ x ^ ((33:ℝ)/200)

lemma Short.eq (h : Short x P) (hx : 256 ≤ x) (hz : z0Param x ≤ bpZ x) (hi : i ∈ P.set) :
    picked x P i = original x i := by
  simp only [picked,icc_oc,show i ∈ Ioc P.lo P.hi from hi,↓reduceIte,original,initial,
    small_iff_prime hx hz h.1 h.2 hi]

lemma Short.bounds (h : Short x P) (hx : 256 ≤ x) (hz : 3 ≤ bpZ x) :
    x ^ ((1:ℝ)/2500) ≤ P.scale ∧ x ^ ((1:ℝ)/7500) ≤ P.scale ∧
    3 ≤ P.scale ∧ P.scale ≤ 2*x := by
  have hx1 : 1 ≤ x := by linarith
  refine ⟨le_trans ?_ h.1.sift,le_trans ?_ h.1.sift,hz.trans h.1.sift,h.2.trans ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · exact (Real.rpow_le_self_of_one_le hx1 (by norm_num)).trans (by linarith)

lemma Short.bilinear (h : Short x P) (hx : 256 ≤ x) (hz : z0Param x ≤ bpZ x) :
    folded a q P.set (original x) γ M =
      bilinearDisc a q M P.scale (picked x P) γ := by
  have hsub : P.set ⊆ dyadicIoc P.scale := by
    intro i hi
    exact mem_Ioc.mpr ⟨h.1.dyad.trans_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans h.1.upper⟩
  unfold folded bilinearDisc
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_subset hsub (fun i _ hi => ?_),mul_sum]
  · refine sum_congr rfl fun i hi => ?_
    rw [h.eq hx hz hi,← mul_assoc,mul_comm (γ u)]
  · simp only [picked,icc_oc,show i ∉ Ioc P.lo P.hi from hi,↓reduceIte,zero_mul]

-- The conductor range is a parameter of the estimate.
variable {band : Band}

lemma short_cost (hGRH : Conjectures.Goldbach.ExploreCentralWindowType2.GrhHyp)
    (hF : PropFouvryHyp) (ha : a ≠ 0) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {M Q : ℝ} {γ : ℕ → ℂ},
      Box x P T Z → Short x P → Window band x Q → Adjacent T Z M → DivisorBounded 3 γ →
      dyad_sum a (moduli a Q) P.set (original x) γ M ≤ C*x/(log x)^A := by
  obtain ⟨C₀,h₀,hpr⟩ := siegelWalfiszSubinterval_prime hGRH (by norm_num : (0:ℝ) < 1 / 7500)
  obtain ⟨C,hC,H⟩ := bp_smallTypeII (band:=band) hF ha C₀ band.pos hA
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 ≤ 4)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (256:ℝ),sieve_bounds,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/25)).eventually_ge_atTop 3]
    with x hx hs hz P T Z M Q γ hb hl hw hm hγ
  have hx16 : 16 ≤ x := by linarith
  obtain ⟨h1,h2,h3⟩ := hb.group hm
  obtain ⟨h4,h5,h6,h7⟩ := hl.bounds hx hz
  obtain ⟨hd,hr,hp⟩ := bp_prime_restrict_props (x:=x) (L_p:=P.lo+1) (U_p:=P.hi)
    (C_SW:=C₀) (by norm_num : (1:ℝ) ≤ 3) h₀ (fun _ => le_rfl) (fun N hN hN' hNx => hpr x N hx16 hN hN' hNx)
  have hc := H x P.scale M 1 Q hx16 hw.wide hw.low h1 (by linarith only [h2])
    (by linarith only [h3]) h4 (hl.2.trans (by
      unfold bpTop
      have := zero_le_one.trans (show (1:ℝ) ≤ x by linarith)
      have := Real.rpow_nonneg this ((33:ℝ)/200)
      linarith)) (picked x P) γ hd hγ hr (siegelWalfiszAt_of_subinterval (hp _ h5 h6 h7))
  rw [first_one (band:=band),sum_filter,sum_singleton,ite_eq_left_iff.mpr (by simp)] at hc
  unfold dyad_sum
  simp only [hl.bilinear hx hs.2.1]
  simpa only [one_mul] using! hc

end
end Complements.RoughBox
