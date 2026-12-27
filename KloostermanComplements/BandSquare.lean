module

public import KloostermanComplements.CutoffRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy in the characters and the moduli with logarithmic losses only -/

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
variable {s : Finset ℕ}

theorem phi_price (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X) (hm : q ∈ box Q) :
    (q.totient:ℝ)⁻¹ ≤ Z^2/Q := by
  obtain ⟨hl,hr⟩ := (inside hq.le).mp hm
  have hp := Nat.totient_pos.mpr (in_box hm)
  rw [le_div_iff₀ hq,mul_comm,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hl.le (by positivity)).trans (hx.phi (in_box hm) (by linarith))

theorem band_point (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X) (hm : q ∈ box Q)
    (a : ℤ) (s I J : Finset ℕ) (F G : ℕ → ℂ) :
    ‖bandEntry a s I J F G q‖ ≤ Z^2/Q *
      ∑ χ ∈ pool s q, ‖twistI F J χ‖ * ‖twistI G I χ‖ := by
  rw [bandEntry,norm_mul,norm_inv,Complex.norm_natCast]
  refine mul_le_mul (phi_price hx hq hu hm) ?_ (norm_nonneg _) (by positivity)
  refine norm_sum_le_of_le _ fun χ _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
    (norm_nonneg _)

theorem band_square (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X)
    (a : ℤ) (s I J : Finset ℕ) (F G : ℕ → ℂ) :
    total a Q (bandEntry a s I J F G)^2 ≤ (Z^2/Q)^2 *
      ((∑ q ∈ box Q, chare s F J q) * ∑ q ∈ box Q, chare s G I q) := by
  let V q := ∑ χ ∈ pool s q, ‖twistI F J χ‖ * ‖twistI G I χ‖
  have he : total a Q (bandEntry a s I J F G) ≤ Z^2/Q * ∑ q ∈ box Q, V q := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show moduli a Q ⊆ box Q from filter_subset ..) (fun _ _ _ => norm_nonneg _)) ?_
    rw [mul_sum]
    exact sum_le_sum fun q h => band_point hx hq hu h a s I J F G
  refine (pow_le_pow_left₀ (by unfold total; positivity) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => chare_nn ..) (fun _ _ => chare_nn ..)
      (fun q _ => sum_mul_sq_le_sq_mul_sq (pool s q) _ _)) (sq_nonneg _)

theorem band_mass (hx : Logs X Z) (hQ : 0 < Q) (hX : Q ≤ X)
    (hm : 1 ≤ M) (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X) (hy : D*W ≤ M)
    (hF : l2 (box M) F ^ 2 ≤ M*A) :
    ∑ q ∈ box Q, chare (FreeNumerator.Conduct.window W D) F (box M) q ≤
      Z^5*Q*(2*(M/W))*(M*A) := by
  have hz := hx.pos
  have := zero_lt_one.trans_le hm
  have he := fixed_band hx hQ.le hX hm hw hd hD
    (T := FreeNumerator.Conduct.window W D) (fun f hf => by
      have hp : 0 < f := (mem_Ioc.mp (mem_filter.mp hf).1).1
      have ht := (in_window hp).mp hf
      exact ⟨hp,ht.1.le,ht.2⟩) F
  have ht := (le_div_iff₀ hw).mpr hy
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    hF (sq_nonneg _) (by positivity))

theorem conductor_price (hx : Logs X Z) (hQ : 0 < Q) (hX : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X)
    (hy : D*W ≤ M) (hz : D*W ≤ N) (ha : 0 ≤ A)
    (hF : l2 (box M) F ^ 2 ≤ M*A) (hG : l2 (box N) G ^ 2 ≤ N*A) (a : ℤ) :
    total a Q (bandEntry a (FreeNumerator.Conduct.window W D) (box N) (box M) F G) ≤
      2*Z^7*A*M*N / W := by
  have := hx.pos
  refine le_of_sq_le_sq ((band_square hx hQ hX ..).trans ?_) (by positivity)
  have he := mul_le_mul (band_mass hx hQ hX hm hw hd hD hy hF)
    (band_mass hx hQ hX hn hw hd hD hz hG) (sum_nonneg fun _ _ => chare_nn ..)
      (by positivity)
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by field_simp)

theorem cutoff_change (hx : Logs X Z) (hQ : 0 < Q) (hX : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X)
    (he : W ≤ D) (hy : D*W ≤ M) (hz : D*W ≤ N) (ha : 0 ≤ A)
    (hF : l2 (box M) F ^ 2 ≤ M*A) (hG : l2 (box N) G ^ 2 ≤ N*A) (a : ℤ) :
    discrepancy a W Q (box N) (box M) F G ≤ discrepancy a D Q (box N) (box M) F G +
      2*Z^7*A*M*N / W :=
  (move_cutoff a Q he ..).trans (add_le_add (le_refl _)
    (conductor_price hx hQ hX hm hn hw hd hD hy hz ha hF hG a))

theorem dyad_energy (hm : 0 ≤ M) (h : ∀ i ∈ box M, ‖F i‖ ≤ A) :
    l2 (box M) F ^ 2 ≤ M*(2*A^2) := by
  rw [l2,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ ∈ box M, A^2 := sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (box_len hm) (sq_nonneg _)).trans_eq (by ring)

end Central

end
end
end Complements
