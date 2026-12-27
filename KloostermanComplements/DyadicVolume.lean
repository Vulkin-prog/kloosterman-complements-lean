module

public import KloostermanComplements.FaceVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the tested volume over integral row heights -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

open Amplification
variable {h p : ℕ} [NeZero h] [NeZero p] {M N S C r s t D : ℝ}
  {q k l : ℤ} {V : Cylinder h p → ℂ}
  {A B : Tet (ZMod p)} {m n : Tet (ZMod h)}
variable {Z Q : ℝ} {a b x y : ℤ}

def arcEnergy (M N S Q : ℝ) (V : Cylinder h p → ℂ) :=
  𝔼 y ∈ dyad M, single M N S Q V y

omit [NeZero h] in
theorem arc_nn : 0 ≤ arcEnergy M N S Q V := expect_nonneg fun _ _ => single_nn

theorem dyadic_rows (hl : Localized M N S V) :
    ∑ m, volume V m (reflected m) r s t q k l ≤
      ∑ b ∈ dyad M, ∑ a ∈ dyad M, ∑ x ∈ dyad M, ∑ y ∈ dyad M,
        volume V (liftTet h a b x y) (reflected (liftTet h a b x y)) r s t q k l := by
  let I := dyad M
  let F (z : Tet ℤ) := liftTet h z.1.2 z.1.1 z.2.1 z.2.2
  let G (m : Tet (ZMod h)) := volume V m (reflected m) r s t q k l
  have he := sum_image_le_of_nonneg (s := (I ×ˢ I) ×ˢ (I ×ˢ I)) (g := F)
    (f := G) (fun _ _ => volume_nn ..)
  simp only [sum_product] at he
  refine le_trans (le_of_eq (Eq.symm ?_)) he
  refine sum_subset (subset_univ _) ?_
  intro m _ hn
  by_contra hh
  obtain ⟨A,hA,_⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨⟨A,B⟩,hB,rfl⟩ := mem_image.mp hA
  obtain ⟨⟨ha,hb,hx,hy⟩,_⟩ := mem_links.mp hB
  refine hn (mem_image.mpr ⟨tet (height m.1.2) (height m.1.1) (height m.2.1) (height m.2.2),
    mem_product.mpr ⟨mem_product.mpr ⟨(hl _ _ hb).1,(hl _ _ ha).1⟩,
      mem_product.mpr ⟨(hl _ _ hx).1,(hl _ _ hy).1⟩⟩,?_⟩)
  simp only [F,tet,liftTet,height_cast]

omit [NeZero h] in
theorem all_arcs (hm : 1 ≤ M) :
    ∑ _b ∈ dyad M, ∑ _a ∈ dyad M, ∑ _x ∈ dyad M, ∑ y ∈ dyad M, single M N S Q V y ≤
      16*M^4*arcEnergy M N S Q V := by
  simp only [sum_const,nsmul_eq_mul]
  rw [← card_mul_expect]
  change ((dyad M).card:ℝ) * (_ * (_ * (_ * arcEnergy M N S Q V))) ≤ _
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ arc_nn
  exact le_trans (le_of_eq (by ring : _ = ((dyad M).card:ℝ)^4))
    ((pow_le_pow_left₀ (by positivity) (dyad_bound hm) 4).trans_eq (by ring))

theorem total_volume (hd : Detection h M N S Z Q r q) (hl : Localized M N S V)
    (hu : UnitBound V) :
    ∑ m, volume V m (reflected m) r s t q k l ≤
      M^4/Z + 16*M^4*arcEnergy M N S Q V := by
  refine (dyadic_rows hl).trans ?_
  refine le_trans (sum_le_sum fun b _ => sum_le_sum fun a ha =>
    sum_le_sum fun x hx => sum_le_sum fun y hy => volume_test hd hl hu ha hx hy) ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ (all_arcs hd.one)
  have hm := hd.mp
  have hz := zero_lt_one.trans_le hd.hz.one
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (all_trials hd hl hu) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (dyad_bound hd.one) (by positivity)).trans_eq (by ring))

theorem scale_volume {H T E : ℝ} (hm : 0 < M) (hz : 0 < Z) (he : 0 ≤ E)
    (hh : M ≤ H) (ht : M ≤ 800*T) :
    (M^4/Z + 16*M^4*E)/(H*T^3) ≤ (100000*√(1/Z+E))^2 := by
  have hp := hm.trans_le hh
  have htp : 0 < T := by linarith
  rw [mul_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  have hi : M^4 ≤ 800^3*(H*T^3) := by
    exact (le_of_eq (by ring : M^4 = M*M^3)).trans
      ((mul_le_mul hh (pow_le_pow_left₀ hm.le ht 3) (by positivity) hp.le).trans_eq (by ring))
  calc
    _ ≤ 16*M^4*(1/Z+E) := by
      rw [mul_add]
      rw [mul_one_div]
      exact add_le_add_left (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by norm_num)) hz.le) _
    _ ≤ 16*(800^3*(H*T^3))*(1/Z+E) := by gcongr
    _ ≤ _ := by
      have h := mul_nonneg (show 0 ≤ 1/Z+E by positivity) (show 0 ≤ H*T^3 by positivity)
      linarith

theorem mean_volume {R T : ℕ} [NeZero R] [NeZero T]
    (hd : Detection h M N S Z Q r q) (hl : Localized M N S V) (hu : UnitBound V)
    (ht : T ≤ h) (hm : M ≤ 800*T) :
    √(aveMass R T V r s t (q,k,l)) ≤ 100000*√(1/Z+arcEnergy M N S Q V) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (frame_count ht (G := fun m => volume V m (reflected m) r s t q k l)
    (fun _ => volume_nn ..)).trans ?_
  have hle : M ≤ h := by linarith [hd.hh,hd.mp]
  exact (div_le_div_of_nonneg_right (total_volume hd hl hu) (by positivity)).trans
    (scale_volume hd.mp (zero_lt_one.trans_le hd.hz.one) arc_nn hle hm)

end Spectrum

end
end
end Complements
