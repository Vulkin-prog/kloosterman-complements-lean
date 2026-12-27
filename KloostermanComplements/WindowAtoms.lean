module

public import KloostermanComplements.ModelMixture
public import KloostermanComplements.PeriodAtom
public import KloostermanComplements.PrimitiveCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short atoms, their common periods and a bound for one pair -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Peaks

open Rows Spectrum Products Insertion
open scoped BigOperators ComplexConjugate

variable {p : ℕ} [NeZero p] {H m n a b k j : ℕ}
  {K U x y z : ℝ} {ξ η : ZMod p}

variable {l l' R d : ℕ} {F G : ZMod p → ℂ}
  {Z D M : ℝ} {χ : DirichletCharacter ℂ d}

def atoms (p l R : ℕ) [NeZero p] (Z K : ℝ) : Set (ZMod p → ℂ) :=
  {F | ∃ (q : ℕ) (_hq : NeZero q) (V : ZMod q → ℂ) (W : ZMod p → ℂ),
    l ∣ q ∧ q ≤ R ∧ Short K W ∧ (∀ ξ, ‖ft V ξ‖ ≤ √Z/q) ∧ F = masked W V}

theorem atom_primitive [NeZero d] [NeZero l] (hf : Short K F)
    (hχ : χ.IsPrimitive) (hd : (d:ℝ) ≤ Z) (hl : l*d ≤ R) :
    masked F (periodic l (fun x => χ x)) ∈ atoms p l R Z K := by
  refine ⟨l*d,inferInstance,_,F,dvd_mul_right _ _,hl,hf,?_,rfl⟩
  intro ξ
  exact (periodic_bound l (LocalCube.ft_dirichlet_norm hχ) ξ).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hd) (Nat.cast_nonneg _))

def capBand (H l l' : ℕ) (K : ℝ) (ξ : ZMod p) :=
  ∑ m ∈ Icc 1 H, if l ∣ m ∧ l' ∣ m then band m K ξ else 0

omit [NeZero p] in
theorem capBand_nn (hk : 1 ≤ K) (H l l' : ℕ) (ξ : ZMod p) : 0 ≤ capBand H l l' K ξ := by
  refine sum_nonneg fun m _ => ?_
  split
  · exact band_nn hk _ _
  · exact le_rfl

omit [NeZero p] in
theorem sub_band (hk : 1 ≤ K) (hm : m ∈ Icc 1 H)
    (h : l ∣ m) (h' : l' ∣ m) (ξ : ZMod p) :
    band m K ξ ≤ capBand H l l' K ξ := by
  unfold capBand
  refine le_trans (le_of_eq ?_) (single_le_sum
    (f := fun n => if l ∣ n ∧ l' ∣ n then band n K ξ else 0) ?_ hm)
  · rw [ite_eq_left (show l ∣ m ∧ l' ∣ m from ⟨h,h'⟩)]
  intro n _
  split
  · exact band_nn hk _ _
  · exact le_rfl

theorem atom_pair (hf : F ∈ atoms p l R Z K) (hg : G ∈ atoms p l' R Z K)
    (hz : 0 ≤ Z) (hk : 0 ≤ K) (z ξ : ZMod p) :
    ‖ft (cross F G z) ξ‖ ≤ 2*Z * capBand (R^2) l l' (2+2*K) ξ := by
  obtain ⟨q,hq,V,A,hl,hqr,ha,hv,rfl⟩ := hf
  obtain ⟨r,hr,W,B,hl',hrr,hb,hw,rfl⟩ := hg
  have hh : Nat.lcm q r ∈ Icc 1 (R^2) := by
    refine mem_Icc.mpr ⟨Nat.lcm_pos (NeZero.pos q) (NeZero.pos r),?_⟩
    rw [sq]
    exact (Nat.lcm_le_mul (NeZero.pos q) (NeZero.pos r)).trans (Nat.mul_le_mul hqr hrr)
  have he := masked_bound ha hb hk hv hw z ξ
  rw [Real.mul_self_sqrt hz] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (sub_band (by linarith) hh (hl.trans (Nat.dvd_lcm_left q r))
      (hl'.trans (Nat.dvd_lcm_right q r)) ξ) (by positivity))

theorem blend_pair (hf : Mixture (atoms p l R Z K) M F)
    (hg : Mixture (atoms p l' R Z K) M G)
    (hz : 0 ≤ Z) (hk : 0 ≤ K) (hm : 0 ≤ M) (z ξ : ZMod p) :
    ‖ft (cross F G z) ξ‖ ≤ 2*Z*M^2 * capBand (R^2) l l' (2+2*K) ξ := by
  have he := capBand_nn (show 1 ≤ 2+2*K by linarith) (R^2) l l' ξ
  refine (mixture_pair hf hg hm (by positivity : 0 ≤ 2*Z * capBand (R^2) l l' (2+2*K) ξ)
    z ξ (fun _ hv _ hw => atom_pair hv hw hz hk z ξ)).trans_eq ?_
  ring

end Peaks

end
end
end Complements
