module

public import KloostermanComplements.BoxWindow
public import KloostermanComplements.BoxDyads
public import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMainPart4

/-! # Discarding weights of small mean absolute value -/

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

open Conjectures.Goldbach.Maynard11over21.TripleDivisor

variable {P T Z : Side}

def costExp (A : ℝ) : ℝ := 2*A + 2*(h5TripleDivisorMain_l1LogExp 9 : ℝ) + 1 + 20

lemma side_sub (P : Side) : P.set ⊆ Icc 1 ⌊2 * (P.hi : ℝ)⌋₊ := by
  intro i hi
  refine mem_Icc.mpr ⟨side_lower P i hi, (mem_Ioc.mp hi).2.trans (Nat.le_floor ?_)⟩
  linarith only [Nat.cast_nonneg (α := ℝ) P.hi]

lemma Box.hi_bound (hb : Box x P T Z) (hx : 0 ≤ x) :
    ((P.hi*T.hi*Z.hi:ℕ):ℝ) ≤ 16*x := hb.upper.trans (by linarith)

/-- Specialize the four-variable discrepancy estimate to a singleton coefficient.
Only the small mass of the difference, not pointwise cancellation, is used. -/
theorem discard (a : ℤ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ {P T Z : Side} {Q : ℝ} {f g h : ℕ → ℂ},
      Box x P T Z → 1 ≤ Q → 2*Q ≤ x ^ ((501:ℝ)/1000) →
      Gap x (costExp A) f → Controlled x g → Controlled x h →
      total a (moduli a Q) P.set T.set Z.set f g h ≤ x / (log x)^A := by
  obtain ⟨x₀,h₀,H⟩ := h5TripleDivisorMain_l1_err_conv4_to_logA a 9 hA
    (by norm_num : (0:ℝ) < 16) (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 16)
  filter_upwards [eventually_ge_atTop x₀,tendsto_log_atTop.eventually_ge_atTop (1:ℝ)]
    with x hx hxlog P T Z Q f g h hb hq hu hf hg hh
  have hx1 : 1 < x := by linarith
  have hq' : 1/2 * Q < x ^ ((11:ℝ)/21) :=
    (show 1/2 * Q ≤ x ^ ((501:ℝ)/1000) by linarith).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num))
  have hs : P.hi * (T.hi:ℝ) * Z.hi * 1 ≤ 16*x := by
    simpa only [Nat.cast_mul,mul_one] using hb.hi_bound (zero_lt_one.trans hx1).le
  have hd := H x (1/2) Q P.hi T.hi Z.hi 1 hx le_rfl (by linarith) hq'
    (by norm_num) (by exact_mod_cast hb.left.hi_pos) (by exact_mod_cast hb.mid.hi_pos)
    (by exact_mod_cast hb.right.hi_pos) hs {1} P.set T.set Z.set 1 f g h
    (B_α:=1) (B₁:=2) (B₂:=1) (B₃:=1) (k_α:=0) (k₁:=2) (k₂:=2) (k₃:=2)
    (by norm_num) (side_sub P) (side_sub T) (side_sub Z)
    zero_le_one zero_le_two zero_le_one zero_le_one
    (by rw [Real.rpow_one]; linarith only [hxlog]) (by decide)
    (by simp) (fun i hi => hf.1 i (side_lower P i hi))
    (fun i hi => by rw [one_mul]; exact hg.size i (side_lower T i hi))
    (fun i hi => by rw [one_mul]; exact hh.size i (side_lower Z i hi))
    (by simpa only [sum_singleton,Pi.one_apply,norm_one,one_mul] using!
      gap_volume hx1.le hf hg hh (hb.hi_bound (zero_lt_one.trans hx1).le) P.lo T.lo Z.lo)
  have he : dyadicIoc (1/2) = {1} := by
    simp only [dyadicIoc,show ⌊(1:ℝ)/2⌋₊ = 0 by norm_num,
      show ⌊2*((1:ℝ)/2)⌋₊ = 1 by norm_num]
    exact pad_set
  rw [he,sum_filter,sum_singleton,ite_eq_left_iff.mpr (by simp)] at hd
  simpa only [sum_singleton,Pi.one_apply,one_mul] using! hd

end
end Complements.RoughBox
