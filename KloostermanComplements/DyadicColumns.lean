module

public import KloostermanComplements.LiftedTwist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A rectangular column estimate with the phase tested on the first coordinate -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Central

open Plane Sampling.Cubes Amplification Mellin FourierModel Filter
open PrimeVariance (DC totient_divisor_lower)
open FreeNumerator (box upto denom den_pos den_dvd ray ch recPhase l2 unit_card)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos transfer_sq slice complete low_diff chiDelta zeta)
open scoped BigOperators ComplexConjugate

variable {p R q c d j k l r i w z f m n D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R₀ Z ε θ δ L ξ η α β H D : ℝ} {a b h e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {ι : Type*}
open FreeNumerator (Segment Logs phase)
variable {x y : Point} {ω : Residue d → Residue d} {b₁ : Point → Point}

theorem dyads_filled (Q N : ℝ) : Filled (dyad Q ×ˢ dyad N) := by
  intro p hp q hq a b ha hb he z hz
  simp only [mem_product,mem_dyad] at hp hq ⊢
  change realPt z ∈ Set.Ioc Q (2*Q) ×ˢ Set.Ioc N (2*N)
  rw [hz]
  exact ((convex_Ioc _ _).prod (convex_Ioc _ _)) hp hq ha hb he

theorem dyads_square (hQ : 0 ≤ Q) (hN : 0 ≤ N) (hx : Q ≤ X) (hy : N ≤ X) :
    dyad Q ×ˢ dyad N ⊆ square (2*X) := by
  intro p hp
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := mem_dyad.mp hl
  obtain ⟨hc,hd⟩ := mem_dyad.mp hr
  rw [mem_square,abs_of_pos (hQ.trans_lt ha),abs_of_pos (hN.trans_lt hc)]
  exact ⟨by linarith,by linarith⟩

def axes (i : Fin 2) : Point := if i = 0 then (1,0) else (0,1)

def pair (F G : ℕ → ℂ) (i : Fin 2) (x : ℤ) := if i = 0 then F x.toNat else G x.toNat

theorem pair_value (F G : ℕ → ℂ) (x : Point) :
    factor axes (pair F G) x = F x.1.toNat * G x.2.toNat := by
  simp [factor,Fin.prod_univ_two,axes,pair,dot]

theorem pair_small (hf : ∀ i, ‖F i‖ ≤ 1) (hg : ∀ i, ‖G i‖ ≤ 1) :
    Plane.small (pair F G) := by
  intro i x
  unfold pair
  split
  · exact hf _
  exact hg _

theorem pair_axes (i : Fin 2) : axes i ≠ 0 ∧ size (axes i) ≤ 1 := by
  unfold axes
  split <;> simp [size]

theorem first_observed (hq : X ≤ Q) (hx : x ∈ visible (dyad Q ×ˢ dyad N)) (y : Point) :
    Allowed X x y ((y.1:ℝ)/x.1) :=
  .inl ⟨(hq.trans (mem_dyad.mp (mem_product.mp (mem_visible.mp hx).1).1).1.le).trans
    (le_abs_self _),rfl⟩

theorem dyads_nat {E : Type*} [AddCommMonoid E] (hq : 0 ≤ Q) (hn : 0 ≤ N)
    (F : Point → E) :
    ∑ x ∈ visible (dyad Q ×ˢ dyad N), F x =
      ∑ q ∈ box Q, ∑ n ∈ box N, if n.Coprime q then F (vector q n) else 0 := by
  rw [visible,sum_filter,sum_product,Model.dyad_sum_nat hq]
  refine sum_congr rfl fun q _ => ?_
  rw [Model.dyad_sum_nat hn]
  exact sum_congr rfl fun n _ => by
    change (if primitive (vector q n) then _ else _) = _
    rw [primitive_vector]
    split <;> simp_all only [vector]

end Central

end
end
end Complements
