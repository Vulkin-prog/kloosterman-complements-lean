module

public import KloostermanComplements.FullDifference
public import FreeNumerator.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # How often a nonzero integer product hits one residue -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Products

open Spectrum Shifts Rows Sampling.Cubes Amplification
open scoped BigOperators ComplexConjugate

variable {h p T R : ℕ} [NeZero p]
  {M N L S C B D Z Q b r : ℝ} {a m n q i j u : ℤ}
  {α β ξ θ θ' : ZMod p} {V : Cylinder h p → ℂ} {g : ZMod p → ℂ}
  {z : ZMod h} {v w : Cylinder h p} {s : Finset ℤ} {f : ℤ → ℝ}
  {d : ℤ → ℤ}
  {U : ℝ} {e k : ℕ} {W : ZMod p → ℂ}
  {ℓ : ZMod p}

structure Modulus (p : ℕ) (M N C S : ℝ) : Prop where
  hm : 2 ≤ M
  mn : M ≤ N
  hc : 1 ≤ C
  lower : M*N ≤ C*p
  upper : (p:ℝ) ≤ C*M*N
  scale : FreeNumerator.Scale (M*N) S

omit [NeZero p] in
theorem Modulus.mp (hp : Modulus p M N C S) : 0 < M := by linarith [hp.hm]

omit [NeZero p] in
theorem Modulus.np (hp : Modulus p M N C S) : 0 < N := hp.mp.trans_le hp.mn

omit [NeZero p] in
theorem Modulus.cp (hp : Modulus p M N C S) : 0 < C := zero_lt_one.trans_le hp.hc

def nonzeroPairs (M N : ℝ) := ((Plane.axis (2*N)).erase 0) ×ˢ dyad M

def productValue (z : ℤ × ℤ) := z.1*z.2

omit [NeZero p] in
theorem product_size (hp : Modulus p M N C S) {z : ℤ × ℤ}
    (hz : z ∈ nonzeroPairs M N) :
    0 < z.2 ∧ productValue z ≠ 0 ∧ |(productValue z:ℝ)| ≤ 4*(M*N) := by
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  obtain ⟨hne,hi⟩ := mem_erase.mp hl
  obtain ⟨hm,hu⟩ := mem_dyad.mp hr
  have hh : 0 < (z.2:ℝ) := hp.mp.trans hm
  have hx : 0 < z.2 := by exact_mod_cast hh
  refine ⟨hx,mul_ne_zero hne hx.ne',?_⟩
  rw [productValue,Int.cast_mul,abs_mul,abs_of_pos hh]
  exact (mul_le_mul (Plane.mem_axis.mp hi) hu hh.le
    (by have := hp.np;positivity)).trans_eq (by ring)

omit [NeZero p] in
theorem exact_count (hp : Modulus p M N C S) {t : Finset (ℤ × ℤ)}
    (ht : t ⊆ nonzeroPairs M N) {r : ℤ} (hr : r ∈ t.image productValue) :
    ((t.filter (fun z => productValue z = r)).card:ℝ) ≤ S := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  obtain ⟨_,hne,hu⟩ := product_size hp (ht hz)
  have he : ((productValue z).natAbs:ℝ) ≤ (M*N)^256 := by
    have hh := hp.scale.base
    rw [Int.cast_natAbs]
    refine hu.trans ?_
    have hi : 4 ≤ (M*N)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hi hp.scale.xpos.le).trans
      ((le_of_eq (pow_succ _ _).symm).trans (pow_le_pow_right₀ hp.scale.xone (by decide)))
  refine FreeNumerator.count_inj (fun v : ℤ × ℤ => v.2.natAbs) ?_ ?_ (hp.scale.tau he)
  · intro u hu
    have hr := (mem_filter.mp hu).2
    rw [← hr,productValue,Int.natAbs_mul]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,by
      rw [← Int.natAbs_mul]
      exact Int.natAbs_ne_zero.mpr (hr.symm ▸ hne)⟩
  intro u hu v hv he
  obtain ⟨hu,hr⟩ := mem_filter.mp hu
  obtain ⟨hv,hr'⟩ := mem_filter.mp hv
  have ha := (product_size hp (ht hu)).1
  have hb := (product_size hp (ht hv)).1
  have hy : u.2 = v.2 := by omega
  have hx : u.1*u.2 = v.1*v.2 := hr.trans hr'.symm
  rw [← hy] at hx
  exact Prod.ext (mul_right_cancel₀ ha.ne' hx) hy

theorem congruent_count (hp : Modulus p M N C S)
    (ht : ∀ i ∈ s, |(i:ℝ)| ≤ 4*(M*N)) (he : ∀ i ∈ s, (i:ZMod p) = ξ) :
    (s.card:ℝ) ≤ 15*C := by
  let code (i : ℤ) := (i-(ξ.val:ℤ))/(p:ℤ)
  have hcode (i : ℤ) (hi : i ∈ s) : (p:ℤ)*code i = i-ξ.val := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (ξ.val:ℤ) i p).mp
      (by rw [he i hi,Int.cast_natCast,ZMod.natCast_zmod_val])
    exact Int.mul_ediv_cancel' hd
  refine FreeNumerator.count_inj code ?_ ?_ ((Plane.axis_size
    (show 1 ≤ 5*C by linarith [hp.hc])).trans_eq (by ring))
  · intro i hi
    have hi' := abs_le.mp (ht i hi)
    have hh : (ξ.val:ℝ) ≤ p := by exact_mod_cast ξ.val_lt.le
    have hq : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
    have hr := mul_le_mul_of_nonneg_right hp.hc hq.le
    apply Plane.mem_axis.mpr
    apply le_of_mul_le_mul_left _ hq
    rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq,abs_le]
    have hc := congrArg (Int.cast (R := ℝ)) (hcode i hi)
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sub] at hc
    constructor <;> linarith [hp.lower,Nat.cast_nonneg (α := ℝ) ξ.val]
  intro i hi j hj hij
  exact sub_left_inj.mp ((hcode i hi).symm.trans
    ((congrArg (fun z => (p:ℤ)*z) hij).trans (hcode j hj)))

theorem product_count (hp : Modulus p M N C S) (ξ : ZMod p) :
    (((nonzeroPairs M N).filter (fun z => (productValue z:ZMod p) = ξ)).card:ℝ)
      ≤ 15*C*S := by
  let t := (nonzeroPairs M N).filter fun z => (productValue z:ZMod p) = ξ
  have hs : ((t.image productValue).card:ℝ) ≤ 15*C := by
    apply congruent_count hp (ξ := ξ)
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact (product_size hp (mem_filter.mp hz).1).2.2
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hz).2
  have ht := card_eq_sum_card_fiberwise (s := t) (f := productValue)
    (t := t.image productValue) fun _ => mem_image_of_mem _
  change (t.card:ℝ) ≤ _
  rw [ht,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ _ (fun i hi =>
    exact_count hp (filter_subset _ _) hi)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hp.scale.pos.le

end Products

end
end
end Complements
