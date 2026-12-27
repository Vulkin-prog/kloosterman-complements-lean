module

public import KloostermanComplements.LowConductors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coprime average after two conductor cutoffs -/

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

theorem band_both (M : ℝ) (a : ℤ) (Q : ℝ) (I s : Finset ℕ) (u v : ℕ → ℂ) :
    total a Q (bandEntry a s I (sourceBand M) u v) ≤
      total a Q (bandEntry a s I (box M) u v) +
      total a Q (bandEntry a s I (box (2*M)) u v) := by
  refine total_split fun q _ => ?_
  simp only [bandEntry,twistI,bands_eq,sum_union (bands_disjoint _),
    mul_add,add_mul,sum_add_distrib]

/-- The sum with the coprime average. -/
def ordinary (a : ℤ) (Q U V N : ℝ) (u v G : ℕ → ℂ) :=
  ∑ q ∈ moduli a Q, ‖∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    u i * v j * FreeNumerator.delta q (target a q) (i*j*n)‖

theorem principal_triple (a : ℤ) (Q U V N : ℝ) (u v G : ℕ → ℂ) :
    ordinary a Q U V N u v G = triple a 1 Q U V N u v G := by
  refine sum_congr rfl fun q hq => ?_
  have hp := in_box (to_box hq)
  have : NeZero q := ⟨hp.ne'⟩
  have hc := target_unit (mem_filter.mp hq).2
  simp only [FreeNumerator.Weights.principal hp hc]

variable (H₀ : Ready X Z C U V M N Q k u v G)
include H₀

theorem Ready.medium (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X)
    (hy : D*W ≤ M) (hz : D*W ≤ N) (a : ℤ) (B : ℕ) :
    total a Q (bandEntry a (FreeNumerator.Conduct.window W D) (box N) (sourceBand M)
      (productSeq U V u v) G) ≤ M*N*(Z^(leakage k B)/W) := by
  have hm := H₀.mpos
  have hn := H₀.npos
  have hZ := H₀.zpos
  have hc := H₀.scale.single hn.le H₀.hn H₀.last H₀.hc H₀.cap
  have hh (T : ℝ) (h₁ : M ≤ T) (h₂ : T ≤ X) :=
    conductor_price H₀.scale.logs H₀.qpos H₀.hq (H₀.m.trans h₁) H₀.n hw hd hD (hy.trans h₁) hz
      (by positivity : 0 ≤ Z^(toll k))
      (H₀.scale.product (hm.le.trans h₁) h₂ H₀.left H₀.right H₀.hc H₀.cap) hc a
  have h₂ : M ≤ 2*M := by linarith
  refine (band_both ..).trans ((add_le_add (hh M le_rfl (h₂.trans H₀.hm))
    (hh (2*M) h₂ H₀.hm)).trans ?_)
  refine le_trans (b := M*N*((6*Z^7*Z^(toll k))/W)) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (medium_fee H₀.scale.logs.big k B) hw.le) (by positivity)

theorem Ready.restore (he : 0 ≤ E) (hw : 1 ≤ W) (h : OneBias U V N u v G B₀ E)
    (hd : 1 ≤ D) (hD : D ≤ 2*X) (hwd : W ≤ D)
    (hy : D*W ≤ M) (hz : D*W ≤ N) (a : ℤ) :
    ordinary a Q U V N u v G ≤ triple a D Q U V N u v G +
      M*N*(Z^(leakage k B₀)/W) + M*N*(Z^(leakage k B₀)*W^3*E) := by
  obtain ⟨hl,hr,_,_⟩ := H₀.sizes.large H₀.m
  have ht := triple_eq (zero_lt_one.trans_le hl) (zero_lt_one.trans_le hr) H₀.sizes.1 a
  have hp := zero_lt_one.trans_le hw
  rw [principal_triple,ht,ht]
  exact (move_cutoff a Q hw ..).trans (add_le_add
    ((move_cutoff a Q hwd ..).trans (add_le_add (le_refl _)
      (H₀.medium hp hd hD hy hz a B₀))) (H₀.low_total he hp.le h a))

end Central

end
end
end Complements
