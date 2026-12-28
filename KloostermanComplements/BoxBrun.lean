module

public import KloostermanComplements.BoxGap
public import Conjectures.RoughBand

/-! # The two Brun weights at the lower cutoff -/

@[expose] public section
namespace Complements.RoughBox
open Conjectures.Goldbach.Maynard11over21 Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Real
open scoped Classical
noncomputable section

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}
variable {l r s U V W R Y : ℕ} {α β γ : ℕ → ℂ}

def initial (z : ℝ) (n : ℕ) : ℂ := if IsRoughGt z n then 1 else 0
def coeff (x : ℝ) (d : ℕ) : ℂ := buchstabAlpha (z0Param x) (bpZ x) d
def original (x : ℝ) := initial (bpZ x)
def middle (x : ℝ) := lift ⌊bpY x⌋₊ (coeff x) (initial (z0Param x))

lemma initial_bound (z : ℝ) (n : ℕ) : ‖initial z n‖ ≤ 1 := by
  unfold initial
  split_ifs <;> simp

lemma coeff_bound (x : ℝ) (d : ℕ) : ‖coeff x d‖ ≤ 1 := by
  simpa only [coeff,Complex.norm_real,Real.norm_eq_abs] using
    abs_buchstabAlpha_le_one (z0Param x) (bpZ x) d

lemma brun_bound (z : ℝ) (r d : ℕ) : |brunWeight z r d| ≤ 1 := by
  unfold brunWeight
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h.1, Int.cast_pow,Int.cast_neg,
      Int.cast_one,abs_pow,abs_neg,abs_one,one_pow]
  · norm_num

lemma brun_nonneg (z : ℝ) (m d : ℕ) :
    0 ≤ brunWeight z (2*m) d - brunWeight z (2*m+1) d := by
  unfold brunWeight
  split_ifs with h₁ h₂ h₂
  · simp
  · exact (h₂ ⟨h₁.1,h₁.2.1,h₁.2.2.trans (Nat.le_succ _)⟩).elim
  · have h' : d.primeFactors.card = 2*m+1 := by
      exact le_antisymm h₂.2.2 (Nat.succ_le_of_lt (lt_of_not_ge (fun hh => h₁ ⟨h₂.1,h₂.2.1,hh⟩)))
    have he : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
      rw [ArithmeticFunction.cardFactors_apply]
      exact (List.toFinset_card_of_nodup
        ((Nat.squarefree_iff_nodup_primeFactorsList h₂.1.ne_zero).mp h₂.1)).symm
    rw [ArithmeticFunction.moebius_apply_of_squarefree h₂.1, he, h', Int.cast_pow,
      Int.cast_neg,Int.cast_one,pow_succ,pow_mul]
    norm_num
  · simp

lemma initial_one (z : ℝ) : initial z 1 = 1 := by
  have h : IsRoughGt z 1 := fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  simp [initial,h]

lemma middle_one (hx : 16 ≤ x) : middle x 1 = 1 := by
  have hY : 1 ≤ ⌊bpY x⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by linarith) (by norm_num))
  rw [middle,lift_one hY,initial_one,coeff]
  simp [buchstabAlpha]

lemma sieve_bounds :
    ∀ᶠ x : ℝ in atTop, 2 ≤ z0Param x ∧ z0Param x ≤ bpZ x ∧
      y0Param x ≤ bpY x ∧ bpY x ≤ x := by
  filter_upwards [eventually_ge_atTop (16:ℝ),z0Param_eventually_ge_log_rpow 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),z0Param_eventually_le_rpow_17,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (2000:ℝ))]
    with x hx hz hl hz' hLL
  have h1 : 1 ≤ x := by linarith
  change 2000 ≤ log (log x) at hLL
  rw [Real.rpow_one] at hz
  refine ⟨hl.trans ((Real.log_le_log (by linarith) (by linarith : x ≤ 2*x)).trans hz),
    hz'.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)), ?_,
    (bp_span hx).2.1.trans (bp_span hx).2.2.2⟩
  exact Real.rpow_le_rpow_of_exponent_le h1 (one_div_le_one_div_of_le (by norm_num) hLL)

lemma whole_part {b : ℕ → ℝ} (hb : ∀ d, b d ≠ 0 → d ≤ Y) (n : ℕ) :
    ∑ d ∈ part Y n, b d = ∑ d ∈ n.divisors, b d := by
  refine sum_subset (filter_subset _ _) fun d hd h => ?_
  by_contra hn
  exact h (mem_filter.mpr ⟨hd,hb d hn⟩)

lemma brun_diff {p m : ℕ → ℝ} (hp : ∀ d, p d ≠ 0 → d ≤ Y)
    (hm : ∀ d, m d ≠ 0 → d ≤ Y)
    (hs : (IsRoughGt z n → (∑ d ∈ n.divisors, p d) = 1 ∧ (∑ d ∈ n.divisors, m d) = 1) ∧
      (¬ IsRoughGt z n → (∑ d ∈ n.divisors, m d) ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, p d)) :
    ‖(lift Y (fun d => (p d:ℂ)) 1 - initial z) n‖ ≤ ∑ d ∈ part Y n, (p d - m d) := by
  simp only [Pi.sub_apply,lift,Pi.one_apply,mul_one,← Complex.ofReal_sum,
    sum_sub_distrib,whole_part hp,whole_part hm,initial]
  by_cases h : IsRoughGt z n
  · simp [h,(hs.1 h).1,(hs.1 h).2]
  · obtain ⟨hm0,hp0⟩ := hs.2 h
    simpa only [h,↓reduceIte,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp0] using
      (show (∑ d ∈ n.divisors, p d) ≤ (∑ d ∈ n.divisors, p d) - (∑ d ∈ n.divisors, m d) by linarith)

lemma gap_extend {p m : ℕ → ℝ} {Y₀ : ℕ} (hy : Y₀ ≤ Y)
    (hp : ∀ d, p d ≠ 0 → d ≤ Y₀) (hm : ∀ d, m d ≠ 0 → d ≤ Y₀) :
    (∑ d ∈ Icc 1 Y, (p d - m d) / (d:ℝ)) =
      ∑ d ∈ Icc 1 Y₀, (p d - m d) / (d:ℝ) := by
  symm
  refine sum_subset (Icc_subset_Icc le_rfl hy) fun d hd hn => ?_
  have h : ¬d ≤ Y₀ := fun hh => hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hh⟩)
  simp [not_ne_iff.mp (mt (hp d) h),not_ne_iff.mp (mt (hm d) h)]

lemma brun_approx {E : ℝ} (hE : 0 ≤ E) :
    ∀ᶠ x : ℝ in atTop, ∃ β : ℕ → ℂ, (∀ d, ‖β d‖ ≤ 1) ∧
      Mass (1/(log x+1)^(E+5)) (lift ⌊bpY x⌋₊ β 1 - initial (z0Param x)) := by
  obtain ⟨x₀,_,C,_,hb⟩ := brun_fundamental_lemma_main_error 1 le_rfl
  filter_upwards [eventually_ge_atTop x₀,sieve_bounds,log_gap hE C] with x hx h hh
  let z := z0Param x
  let r := ⌊(log (log x))^2 / 4⌋₊
  let p := brunWeight z (2*r)
  let m := brunWeight z (2*r+1)
  have he := hb x z hx h.1 le_rfl
  obtain ⟨hp,hp'⟩ := he (2*r) (Or.inl rfl)
  obtain ⟨hm,hm'⟩ := he (2*r+1) (Or.inr rfl)
  have hs : ∀ d, p d ≠ 0 → d ≤ ⌊y0Param x⌋₊ :=
    fun d hd => Nat.le_floor (hp d hd).2
  have ht : ∀ d, m d ≠ 0 → d ≤ ⌊y0Param x⌋₊ :=
    fun d hd => Nat.le_floor (hm d hd).2
  have hy := Nat.floor_mono h.2.2.1
  refine ⟨fun d => (p d:ℂ),fun d => ?_,?_⟩
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using brun_bound z (2*r) d
  refine mass_from_divisors (Y:=⌊bpY x⌋₊) (w:=fun d => p d - m d)
    (brun_nonneg z r) (fun n hn => brun_diff (fun d hd => (hs d hd).trans hy)
      (fun d hd => (ht d hd).trans hy) (brunWeight_sieve_bounds z r hn)) ?_
  rw [gap_extend hy hs ht]
  have h₁ := (abs_le.mp (hp' (fun _ => 1) rfl (by simp) (by simp))).2
  have h₂ := (abs_le.mp (hm' (fun _ => 1) rfl (by simp) (by simp))).1
  simp only [div_eq_mul_inv,one_mul] at h₁ h₂
  simp only [div_eq_mul_inv,sub_mul,sum_sub_distrib]
  apply le_trans _ hh
  unfold p m
  linarith only [h₁,h₂]

end
end Complements.RoughBox
