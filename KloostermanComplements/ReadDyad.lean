module

public import KloostermanComplements.MinorEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Read the actual cyclic error on one of the two product dyads -/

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
variable {P : ℕ} {f₀ : ZMod P → ℂ}

def sampled (f₀ : ZMod P → ℂ) (i : ℕ) := f₀ i

theorem read_count (hm : 0 ≤ M) (hn : 0 ≤ N) (hq : 0 ≤ Q) (a : ℤ)
    (F G : ℤ → ℂ) :
    Amplification.raw M N Q a F G =
      countTotal a Q (box N) (box M) (fun i => F i) (fun j => G j) := by
  rw [Amplification.raw,countTotal,total,moduli,sum_filter,sum_filter,Model.dyad_sum_nat hq]
  refine sum_congr rfl fun q _ => ?_
  split
  · rw [Amplification.response,countEntry,Model.dyad_sum_nat hn]
    refine congrArg norm (sum_congr rfl fun n _ => ?_)
    rw [sum_filter,sum_filter,Model.dyad_sum_nat hm,mul_sum]
    exact sum_congr rfl fun m _ => by rw [mul_ite,mul_zero,mul_comm (G _)]
  rfl

theorem count_scale (a : ℤ) (Q : ℝ) (I J : Finset ℕ) (F G : ℕ → ℂ)
    (hb : 0 < B) (ha : 0 < A) :
    countTotal a Q I J F G =
      B*A*countTotal a Q I J (fun i => (B:ℂ)⁻¹*F i) (fun i => (A:ℂ)⁻¹*G i) := by
  rw [countTotal,countTotal,total,total,mul_sum]
  have hb' : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ha' : (A:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine sum_congr rfl fun q _ => ?_
  rw [← abs_of_pos (mul_pos hb ha),← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,
    Complex.ofReal_mul,countEntry,countEntry,mul_sum]
  refine congrArg norm (sum_congr rfl fun n _ => ?_)
  rw [← mul_sum]
  field_simp

def RawCriterion (M N Q T L : ℝ) (a : ℤ) : Prop :=
  ∀ {P : ℕ} [Fact P.Prime] {F G : ℤ → ℂ} {f : ZMod P → ℂ}, Amplification.Model M F f →
    (∀ n ∈ dyad N, ‖G n‖ ≤ 1) → gowersNorm 3 f ≤ T →
    Amplification.raw M N Q a F G ≤ L

theorem scale_value {z : ℂ} (ha : 0 < A) (hz : ‖z‖ ≤ A) : ‖(A:ℂ)⁻¹*z‖ ≤ 1 := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (inv_mul_cancel₀ ha.ne')

theorem RawCriterion.bound [Fact P.Prime] (h : RawCriterion M N Q T L a)
    (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hp : 10*M < P) (hp' : (P:ℝ) < 20000*M)
    (hb : 1 ≤ B) (hf : ∀ i, ‖f₀ i‖ ≤ B) (ht : gowersNorm 3 f₀ ≤ T)
    (ha : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) :
    countTotal a Q (box N) (box M) (sampled f₀) G ≤ B*A*L := by
  have hb' := zero_lt_one.trans_le hb
  let F' (z : ℤ) := (B:ℂ)⁻¹ * f₀ z
  let G' (z : ℤ) := (A:ℂ)⁻¹ * G z.toNat
  let f' (x : ZMod P) := (B:ℂ)⁻¹ * f₀ x
  have he : Amplification.Model M F' f' :=
    ⟨hp,hp',fun i => scale_value hb' (hf i),fun _ _ => rfl⟩
  have hg' (n : ℤ) (h₀ : n ∈ dyad N) : ‖G' n‖ ≤ 1 := by
    refine scale_value ha (hg _ ?_)
    change n.toNat ∈ Model.slab N
    rw [← Model.nat_dyad hn.le,Int.toNat_of_nonneg (Model.dyad_positive hn.le h₀).le]
    exact h₀
  have ht' : gowersNorm 3 f' ≤ T := by
    unfold f'
    rw [gowersNorm_const_mul 2,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb']
    exact (mul_le_of_le_one_left (gowersNorm_nonneg 2 _) (inv_le_one_of_one_le₀ hb)).trans ht
  have hu := h he hg' ht'
  rw [read_count hm.le hn.le hq.le] at hu
  rw [count_scale _ _ _ _ _ _ hb' ha]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [F',G',Int.cast_natCast,Int.toNat_natCast,sampled] using hu

end Central

end
end
end Complements
