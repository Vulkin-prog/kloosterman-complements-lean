module

public import KloostermanComplements.SingleVertex
public import KloostermanComplements.ReciprocalGap
public import KloostermanComplements.SelectVertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corollary 5.3 with a shorter interval and a sharper final window -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rows

open Amplification
open scoped BigOperators

open Filter

variable {M N Z B b : ℝ} {a x y d : ℤ} {s : Finset ℤ} {f : ℤ → ℝ}

theorem extract_vertex (hz : Threshold B Z) (hb : 6 ≤ B) (hZ : 41*B^2 ≤ Z)
    (hm : Z^85 ≤ M) (hn : M ≤ N) (hs : s ⊆ dyad M)
    (hw : ∀ i ∈ s, Near (i*f i-b) (Z/N))
    (ht : 32*M^3/(B*Z) < ((triples s f (Z/(M*N))).card:ℝ)) :
    ∃ a ∈ s, Simple Z (Z^41/(M*N)) (f a) := by
  have ht' : Z^49 ≤ M := (pow_le_pow_right₀ hz.one (by decide : 49 ≤ 85)).trans hm
  obtain ⟨a,x,y,h,ha,hx,hy,hd,gx,gy⟩ := select_simple hz hb ht' hn hs hw ht
  obtain ⟨p⟩ := piece (hs h.1) (hw _ h.1) ha
  obtain ⟨r⟩ := piece (hs h.2.1) (hw _ h.2.1) hx
  obtain ⟨v⟩ := piece (hs h.2.2.1) (hw _ h.2.2.1) hy
  obtain ⟨q⟩ := piece (hs h.2.2.2.1) (hw _ h.2.2.2.1) hd
  refine ⟨a,h.1,p.single hz.constant hZ (zero_lt_one.trans_le (hz.marker ht')) hn ?_⟩
  exact p.isolate q r v ((by norm_num : (12:ℝ) ≤ 10^100).trans hz.big)
    hm hn h.2.2.2.2 rfl (zero_lt_one.trans_le hz.constant) gx gy

def ParallelogramBound (C : ℝ) (m n : ℕ) :=
  ∀ᶠ Z : ℝ in atTop, ∀ {M N b : ℝ} {s : Finset ℤ} {f : ℤ → ℝ},
    Z^m ≤ M → M ≤ N → s ⊆ dyad M → (∀ i ∈ s, Near (i*f i-b) (Z/N)) →
    M^3/(C*Z) ≤ ((triples s f (Z/(M*N))).card:ℝ) →
    ∃ a ∈ s, Simple Z (Z^n/(M*N)) (f a)

variable {C : ℝ}

theorem corollary_5_3_stronger (hc : 1 ≤ C) : ParallelogramBound C 85 41 := by
  have hh : 6 ≤ 100*C := by linarith
  filter_upwards [eventual_threshold (show 1 ≤ 100*C by linarith),
    eventually_ge_atTop (41*(100*C)^2)] with Z hz he M N b s f hm hn hs hw ht
  have hp := zero_lt_one.trans_le hz.one
  have hc' := zero_lt_one.trans_le hc
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hm
  refine extract_vertex hz hh he hm hn hs hw (lt_of_lt_of_le ?_ ht)
  field_simp
  norm_num

theorem corollary_5_3 (hc : 1 ≤ C) : ParallelogramBound C 170 43 := by
  filter_upwards [corollary_5_3_stronger hc,eventually_ge_atTop (1:ℝ)]
    with Z h hz M N b s f hm hn hs hw ht
  have hp := zero_lt_one.trans_le ((one_le_pow₀ hz).trans hm)
  have hn' := hp.trans_le hn
  obtain ⟨a,ha,q,hq,hb,hr⟩ := h ((pow_le_pow_right₀ hz (by decide : 85 ≤ 170)).trans hm)
    hn hs hw ht
  exact ⟨a,ha,q,hq,hb,hr.mono (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hz (by decide)) (by positivity))⟩

end Rows

end
end
end Complements
