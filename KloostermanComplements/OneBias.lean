module

public import KloostermanComplements.LogMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Any of the three inputs can carry the interval hypothesis -/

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

open FreeNumerator.Conduct (twistI chare chare_nn fixed_band in_window)
open DirichletCharacter
variable {s : Finset ℕ} {χ : DC q} {ψ : DC d}
    {E L₀ D₁ R₁ x y t : ℝ} {K₀ B₀ A₀ v₀ j₀ : ℕ}

structure Ready (X Z C U V M N Q : ℝ) (k : ℕ) (u v G : ℕ → ℂ) : Prop where
  scale : LogBox X Z
  hc : 1 ≤ C
  cap : C ≤ Z
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  hm : 2*M ≤ X
  hn : N ≤ X
  hq : Q ≤ X
  sizes : Short M U V
  left : Mild C k U u
  right : Mild C k V v
  last : Mild C k N G

def OneBias (U V N : ℝ) (u v G : ℕ → ℂ) (B : ℕ) (E : ℝ) :=
  Bias U B E u ∨ Bias V B E v ∨ Bias N B E G

theorem three_cost {x₁ x₂ x₃ P₁ P₂ P₃ : ℝ}
    (hx : 0 ≤ x₁) (hy : 0 ≤ x₂) (hz : 0 ≤ x₃)
    (hx' : x₁ ≤ P₁*Z) (hy' : x₂ ≤ P₂*Z) (hz' : x₃ ≤ P₃*Z)
    (he : x₁ ≤ W*(P₁*Y*E) ∨ x₂ ≤ W*(P₂*Y*E) ∨ x₃ ≤ W*(P₃*Y*E)) :
    x₁*x₂*x₃ ≤ W*(P₁*P₂)*P₃*Z^2*E*Y := by
  have hh {a b c : ℝ} (ha : x₁ ≤ a) (hb : x₂ ≤ b) (hc : x₃ ≤ c) :
      x₁*x₂*x₃ ≤ a*b*c :=
    mul_le_mul (mul_le_mul ha hb hy (hx.trans ha)) hc hz
      (mul_nonneg (hx.trans ha) (hy.trans hb))
  rcases he with h|h|h
  · exact (hh h hy' hz').trans_eq (by ring)
  · exact (hh hx' h hz').trans_eq (by ring)
  · exact (hh hx' hy' h).trans_eq (by ring)

theorem low_char [NeZero q] (hc : χ ∈ pool (FreeNumerator.Conduct.window 1 W) q) :
    1 < (χ.conductor:ℝ) ∧ (χ.conductor:ℝ) ≤ W := by
  rw [mem_pool,in_window (Nat.pos_of_ne_zero χ.conductor_ne_zero)] at hc
  exact hc

theorem low_count [NeZero q] (hw : 0 ≤ W) :
    ((pool (FreeNumerator.Conduct.window 1 W) q).card:ℝ) ≤ W^2 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (Sampling.shortList_sq q hw)
  intro χ hχ
  exact mem_filter.mpr ⟨mem_univ _,(low_char hχ).2⟩

variable (H₀ : Ready X Z C U V M N Q k u v G)
include H₀

theorem Ready.mpos : 0 < M := zero_lt_one.trans_le H₀.m
theorem Ready.npos : 0 < N := zero_lt_one.trans_le H₀.n
theorem Ready.qpos : 0 < Q := zero_lt_one.trans_le H₀.q
theorem Ready.zpos : 0 < Z := H₀.scale.logs.pos
theorem Ready.twists [NeZero q] (he : 0 ≤ E) (h : OneBias U V N u v G B₀ E)
    (hχ : χ ∈ pool (FreeNumerator.Conduct.window 1 W) q) :
    ‖twistI (productSeq U V u v) (sourceBand M) χ‖ * ‖twistI G (box N) χ‖ ≤
      W*M*N*(Z^(toll k))^2*E*tau q^B₀ := by
  obtain ⟨hU,hV,hU',hV'⟩ := H₀.sizes.large H₀.m
  have hu := zero_lt_one.trans_le hU
  have hv := zero_lt_one.trans_le hV
  have hm : M ≤ X := by linarith [H₀.m,H₀.hm]
  have h₁ := H₀.scale.twist hu.le (hU'.trans hm) H₀.left H₀.cap χ
  have h₂ := H₀.scale.twist hv.le (hV'.trans hm) H₀.right H₀.cap χ
  have h₃ := H₀.scale.twist H₀.npos.le H₀.hn H₀.last H₀.cap χ
  obtain ⟨hc,hd⟩ := low_char hχ
  rw [twist_product hu hv H₀.sizes.1,norm_mul,← H₀.sizes.1]
  refine three_cost (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h₁ h₂ h₃ ?_
  rcases h with h|h|h
  · exact .inl (h.twist hu.le he hc hd)
  · exact .inr (.inl (h.twist hv.le he hc hd))
  · exact .inr (.inr (h.twist H₀.npos.le he hc hd))

end Central

end
end
end Complements
