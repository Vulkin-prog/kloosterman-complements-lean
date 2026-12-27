module

public import KloostermanComplements.CommonSet
public import KloostermanComplements.ArcDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covering each row by a single exceptional set and minor packets -/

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

structure Cover (M N S Z Q : ℝ) : Prop where
  mp : 0 < M
  np : 0 < N
  sp : 0 < S
  zp : 1 ≤ Z
  size : 4*S ≤ Z
  short : 12*Q*S < N

def fine (M N S Z : ℝ) (b : ℝ) (m : ℤ) (α : ZMod p) (q : ℤ) :=
  if q ∣ m ∧ eligible (M/q) N Z b q (m/q) α
  then disk p (packetRadius M N S q) (q*frac α) q else ∅

theorem on_disk (hn : Near (q*frac (α-β)) r) : β ∈ disk p r (q*frac α) q :=
  mem_disk.mpr ((((mod_sub α β).mul q).sub hn).change (by ring) (by simp))

omit [NeZero p] in
theorem Cover.choice (hc : Cover M N S Z Q) (hd : q ∣ m)
    (hw : Near (m*frac α-b) (2*(S/N))) :
    Near (((m/q:ℤ):ℝ)*(q*frac α)-b) (Z/N) := by
  rw [← mul_assoc,← Int.cast_mul,Int.ediv_mul_cancel hd]
  rw [← mul_div_assoc] at hw
  exact hw.mono (div_le_div_of_nonneg_right (by linarith [hc.size,hc.sp]) hc.np.le)

theorem covered (hc : Cover M N S Z Q) (hi : m ∈ dyad M)
    (hw : Near (m*frac α-b) (2*(S/N))) (hx : window N S m (α-β))
    (ha : regularArc M N S Q (α-β)) :
    β ∈ common p M N Z Q ∪ ((caps Q).biUnion fun k => fine M N S Z b m α k) := by
  obtain ⟨k,hk,hd,he⟩ := divisor_arc hc.mp hc.np hc.sp hc.short hi hx ha
  have hp : (0:ℤ) < k := by exact_mod_cast (mem_caps.mp hk).1
  have hq : ((k:ℤ):ℝ) ≤ Q := by exact_mod_cast (mem_caps.mp hk).2
  have ht := on_disk (q := k) (by simpa only [Int.cast_natCast] using he)
  by_cases hm : Simple Z (Z^41/(M/(k:ℤ)*N)) (((k:ℤ):ℝ)*frac α)
  · exact mem_union_left _ (common_member hc.mp hc.np hc.sp hc.zp hc.size hp hq hm ht)
  have hh : eligible (M/(k:ℤ)) N Z b k (m/k) α := ⟨hc.choice hd hw,hm⟩
  refine mem_union_right _ (mem_biUnion.mpr ⟨k,hk,?_⟩)
  rwa [fine,ite_eq_left (And.intro hd hh)]

def badMass (M N Z Q : ℝ) (W : ZMod p → ℂ) :=
  ∑ β ∈ common p M N Z Q, ‖ft W β‖^2

def packetBill (M N S B Q b : ℝ) (g : ZMod p → ℂ) (θ : ZMod p) (m : ℤ) :=
  badMass M N (B^4) Q (derivative g θ m) + minorWeight M N S B Q b g θ m

theorem bill_nn : 0 ≤ packetBill M N S B Q b g θ m :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (minor_nonneg _)

theorem fine_cost (α : ZMod p) (q : ℤ) :
    ∑ β ∈ fine M N S (B^4) b m α q, ‖ft (derivative g θ m) β‖^2 ≤
      localPeak M N S B b g θ m q := by
  unfold fine
  split
  · rename_i hi
    rw [localPeak,ite_eq_left hi.1]
    exact peak_greatest hi.2 _ _
  rw [sum_empty]
  exact local_nonneg ..

theorem union_cost {ι : Type*} [DecidableEq ι] (A B : Finset ι) {W : ι → ℝ}
    (hw : ∀ i, 0 ≤ W i) : ∑ i ∈ A ∪ B, W i ≤ (∑ i ∈ A, W i) + ∑ i ∈ B, W i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _)

theorem family_cost {ι κ : Type*} [DecidableEq ι] (s : Finset κ)
    (F : κ → Finset ι) {W : ι → ℝ} (hw : ∀ i, 0 ≤ W i) :
    ∑ i ∈ s.biUnion F, W i ≤ ∑ j ∈ s, ∑ i ∈ F j, W i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (union_cost _ _ hw).trans (add_le_add_right ih _)

def family (p : ℕ) [NeZero p] (M N S Z Q b : ℝ) (m : ℤ) (α : ZMod p) :=
  common p M N Z Q ∪ ((caps Q).biUnion fun k => fine M N S Z b m α k)

theorem family_bound (α : ZMod p) :
    ∑ β ∈ family p M N S (B^4) Q b m α, ‖ft (derivative g θ m) β‖^2 ≤
      packetBill M N S B Q b g θ m := by
  let W (β : ZMod p) := ‖ft (derivative g θ m) β‖^2
  have hw : ∀ β, 0 ≤ W β := fun _ => sq_nonneg _
  refine (union_cost _ _ hw).trans (add_le_add_right ?_ _)
  exact (family_cost _ _ hw).trans (sum_le_sum fun k _ => fine_cost α k)

end Products

end
end
end Complements
