module

public import KloostermanComplements.BandSquare
public import KloostermanComplements.NaturalProduct
public import KloostermanComplements.PowerRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite price of the three contributions in the central estimate -/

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
open MeasureTheory
open scoped FourierTransform SchwartzMap Topology
variable {y u₀ v₀ : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)} {Ψ : ℝ → ℂ}
variable {P : ℕ} {f₀ : ZMod P → ℂ}

def top (M : ℝ) := M^(1/600:ℝ)
def bottom (M : ℝ) := M^(1/6000:ℝ)

def uniformCost (M N Z ε L : ℝ) :=
  Z^4*Z*L + 4*N*Z*M^(1+(ε-(1/600:ℝ)/2))*Z^2*bottom M^2

def smoothCost (Y M N Q Z : ℝ) :=
  41*Z*Z*(4*Z^2)*top M^2*Model.height M*price Y Q N Z (top M) Z Z

def bandCost (M N Z : ℝ) := 8*Z^9*M*N/bottom M

def bill (Y M N Q Z ε L : ℝ) :=
  2*(uniformCost M N Z ε L + (smoothCost Y M N Q Z + bandCost M N Z))

structure Prepared (a : ℤ) (Y X M N Q Z ε L : ℝ) : Prop where
  range : Range Y X Z Q N (top M) a
  size : 4 ≤ M
  nsize : 1 ≤ N
  qsize : Q ≤ X
  cutoff : top M ≤ 2*X
  room : top M*bottom M ≤ M ∧ top M*bottom M ≤ N
  columns : Columns Z
  divisor : ∀ i : ℕ, (i:ℝ) ≤ 8000*M → tau i ≤ Z
  small : M^ε ≤ Z
  raw : ∀ U, M ≤ U → U ≤ 2*M → RawCriterion U N Q (M^(-Model.gain)) L a

theorem levels (hm : 1 ≤ M) :
    1 ≤ bottom M ∧ bottom M ≤ top M ∧ (Model.index M:ℝ) ≤ top M :=
  ⟨Real.one_le_rpow hm (by norm_num),Real.rpow_le_rpow_of_exponent_le hm (by norm_num),
    (Model.scale_index hm).2.1⟩

theorem dyad_band (hm : 0 ≤ M) (hu : M ≤ U) (hv : U ≤ 2*M) : box U ⊆ sourceBand M := by
  intro i hi
  obtain ⟨hl,hr⟩ := (inside (hm.trans hu)).mp hi
  exact (mem_sourceBand hm).mpr ⟨hu.trans_lt hl,by linarith⟩

variable (H₀ : Prepared a Y X M N Q Z ε L)
include H₀

theorem Prepared.one : 1 ≤ M := by linarith [H₀.size]
theorem Prepared.mpos : 0 < M := zero_lt_one.trans_le H₀.one
theorem Prepared.zpos : 0 < Z := H₀.range.logs.pos

theorem Prepared.change (hu : M ≤ U) (hv : U ≤ 2*M)
    (hf : ∀ i ∈ box U, ‖F i‖ ≤ Z) (hg : ∀ n ∈ box N, ‖G n‖ ≤ Z) :
    discrepancy a (bottom M) Q (box N) (box U) F G ≤
      discrepancy a (top M) Q (box N) (box U) F G + bandCost M N Z := by
  have hn := H₀.range.npos
  have hm := H₀.mpos
  obtain ⟨hw,hd,_⟩ := levels H₀.one
  have hz := H₀.zpos
  have hw' := zero_lt_one.trans_le hw
  refine (cutoff_change H₀.range.logs H₀.range.qpos H₀.qsize (H₀.one.trans hu)
    H₀.nsize hw' (hw.trans hd) H₀.cutoff hd (H₀.room.1.trans hu)
    H₀.room.2 (by positivity) (dyad_energy (hm.le.trans hu) hf)
    (dyad_energy hn.le hg) a).trans (add_le_add (le_refl _) ?_)
  unfold bandCost
  calc
    _ ≤ 2*Z^7*(2*Z^2)*(2*M)*N/bottom M := by gcongr
    _ = _ := by ring

theorem Prepared.uniform [Fact P.Prime] (hu : M ≤ U) (hv : U ≤ 2*M)
    (hl : 4000*M ≤ P) (hr : (P:ℝ) ≤ 8000*M)
    (hf : ∀ i, ‖f₀ i‖ ≤ Z^4) (hu₃ : gowersNorm 3 f₀ ≤ M^(-Model.gain))
    (hF : FourierBounds f₀ M ε) (hg : ∀ n ∈ box N, ‖G n‖ ≤ Z) :
    discrepancy a (bottom M) Q (box N) (box U) (sampled f₀) G ≤ uniformCost M N Z ε L := by
  have hm := H₀.mpos
  have h := H₀.range
  exact error_projection h.qpos h.npos hm h.divisor h.logs.one (levels H₀.one).1
    H₀.zpos hg (hm.trans_le hu) (by linarith) (by linarith)
    (one_le_pow₀ h.logs.one) hf hu₃ hF (H₀.raw U hu hv)

theorem Prepared.smooth (hu : M ≤ U) (hv : U ≤ 2*M)
    (b₁ : Parameters M (Model.height M) B C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hb : B ≤ Z) (hc : C ≤ Z) {E : Model.Series ι} (he : Source E M (4*Z^2))
    (hf : ∀ i, ‖Model.smooth E (Model.index M) M (Model.height M) w₀ Ψ i‖ ≤ M^ε)
    (hg : ∀ n ∈ box N, ‖G n‖ ≤ Z) :
    discrepancy a (bottom M) Q (box N) (box U)
        (Model.smooth E (Model.index M) M (Model.height M) w₀ Ψ) G ≤
      smoothCost Y M N Q Z + bandCost M N Z := by
  have hr := H₀.range
  have hz := H₀.zpos
  have hn := hr.npos
  have hq := hr.qpos
  have ht := hr.wpos
  have hy := hr.powers
  have hw' := b₁.tpos
  have hb' := b₁.bpos
  have hc' := b₁.cpos
  have he' := (levels H₀.one).2.2
  refine (H₀.change hu hv (fun i _ => (hf i).trans H₀.small) hg).trans
    (add_le_add ?_ (le_refl _))
  refine (hr.smooth H₀.columns hz b₁ hw he he' (Segment.all U)
    (dyad_band H₀.mpos.le hu hv) hz hg).trans ?_
  have hp : 0 ≤ price Y Q N Z (top M) Z Z := by unfold price firstPrice secondPrice;positivity
  unfold smoothCost
  gcongr

theorem Prepared.residual [Fact P.Prime] (hU : 0 < U) (hV : 0 < V) (huv : U*V = M)
    (hl : 4000*M ≤ P) (hr : (P:ℝ) ≤ 8000*M)
    (hu : ∀ i ∈ box U, ‖u i‖ ≤ Z) (hv : ∀ j ∈ box V, ‖v j‖ ≤ Z)
    (hs : Estimates P M U V ε (liftSeq u) (liftSeq v) w₀ Ψ) :
    ∀ x, ‖errorCycle P M U V (liftSeq u) (liftSeq v) w₀ Ψ x‖ ≤ Z^4 := by
  intro x
  have hz : 2 ≤ Z := by linarith [H₀.range.logs.big]
  have he := Model.convolution_le hU hV (by linarith [H₀.mpos] : 4*(U*V) < P)
    H₀.zpos.le (liftSeq_bound hU.le hu) (liftSeq_bound hV.le hv) x
  have h₀ := H₀.divisor x.val ((Nat.cast_lt.mpr x.val_lt).le.trans hr)
  have hc := (hs.point x.val).trans H₀.small
  rw [errorCycle,Pi.sub_apply]
  refine (norm_sub_le ..).trans ((add_le_add (he.trans
    (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))) hc).trans ?_)
  have hx : 1 ≤ Z := by linarith
  calc
    _ ≤ 2*Z^3 := by nlinarith [le_self_pow₀ hx (by decide : (3:ℕ) ≠ 0)]
    _ ≤ _ := by rw [pow_succ' Z 3];gcongr

end Central

end
end
end Complements
