module

public import KloostermanComplements.DirectLifts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The determinant of the actual columns recovers both moduli -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {a q Q p p' l r r' n n' m m' t t' b b' k k' D : ℤ}

def delta (m m' b b' : ℤ) := m*b' - m'*b

theorem recover (hb : q*b = Q*l*m + a*r) (hb' : q*b' = Q*l*m' + a*r') :
    delta m m' b b'*q = a*(r'*m-r*m') ∧
    delta m m' b b'*l*Q = a*(r'*b-r*b') := by
  unfold delta
  constructor
  · linear_combination m*hb' - m'*hb
  · linear_combination b*hb' - b'*hb

theorem recover_iff (hd : delta m m' b b' ≠ 0) :
    (q*b = Q*l*m + a*r ∧ q*b' = Q*l*m' + a*r') ↔
    delta m m' b b'*q = a*(r'*m-r*m') ∧
    delta m m' b b'*l*Q = a*(r'*b-r*b') := by
  refine ⟨fun h => recover h.1 h.2,?_⟩
  rintro ⟨hq,hQ⟩
  constructor
  · apply mul_left_cancel₀ hd
    unfold delta at *
    linear_combination b*hq - m*hQ
  · apply mul_left_cancel₀ hd
    unfold delta at *
    linear_combination b'*hq - m'*hQ

def firstRow (a D l r r' k : ℤ) : Point := (r*l*D + k*a*r',-k*a*r)

def lastRow (a D l r r' k' : ℤ) : Point := (k'*a*r',r'*l*D-k'*a*r)

theorem rows_eval (hQ : D*l*Q = a*(r'*b-r*b'))
    (hk : r*(p*t-b) = Q*k) (hk' : r'*(p'*t'-b') = Q*k') :
    dot (firstRow a D l r r' k) (b,b') = r*p*l*D*t ∧
    dot (lastRow a D l r r' k') (b,b') = r'*p'*l*D*t' := by
  simp only [firstRow,lastRow,dot]
  constructor
  · linear_combination -k*hQ - l*D*hk
  · linear_combination -k'*hQ - l*D*hk'

theorem rows_det (hQ : D*l*Q = a*(r'*b-r*b'))
    (hk : r*(p*t-b) = Q*k) (hk' : r'*(p'*t'-b') = Q*k') :
    Q*det (firstRow a D l r r' k) (lastRow a D l r r' k') =
      -a*l*D*r*r'*(r*p'*t' - r'*p*t) := by
  simp only [firstRow,lastRow,det]
  linear_combination l*D*r*r'*hQ + a*l*D*r^2*hk' - a*l*D*r'^2*hk

theorem rows_independent (ha : a ≠ 0) (hl : l ≠ 0) (hd : D ≠ 0)
    (hr : r ≠ 0) (hr' : r' ≠ 0) (hq : Q ≠ 0) (hQ : D*l*Q = a*(r'*b-r*b'))
    (hk : r*(p*t-b) = Q*k) (hk' : r'*(p'*t'-b') = Q*k') :
    det (firstRow a D l r r' k) (lastRow a D l r r' k') ≠ 0 ↔
    r*p'*t' ≠ r'*p*t := by
  have he := rows_det hQ hk hk'
  have hn := congrArg (· ≠ (0:ℤ)) he
  simpa [hq,ha,hl,hd,hr,hr',sub_eq_zero] using hn

theorem factor_small (hp : Prime p) (hpa : ¬ p ∣ a) (hpr : ¬ p ∣ r)
    (hk : r*(p*t-b) = Q*k) {A : Point} (he : dot (firstRow a D l r r' k) (b,b') = r*p*l*D*t)
    (hA : det A (firstRow a D l r r' k) = 0) :
    p ∣ b * dot A (b,b') := by
  by_cases hx : p ∣ dot A (b,b')
  · exact dvd_mul_of_dvd_right hx _
  have hid : (firstRow a D l r r' k).2 * dot A (b,b') =
      A.2 * (r*p*l*D*t) := by
    rw [← he]
    simp only [dot,det] at hA ⊢
    linear_combination b*hA
  have hd : p ∣ (firstRow a D l r r' k).2 * dot A (b,b') := by
    rw [hid]
    exact ⟨A.2*r*l*D*t,by ring⟩
  have h₀ : p ∣ -k*a*r := (hp.dvd_or_dvd hd).resolve_right hx
  have h₁ := (hp.dvd_or_dvd ((hp.dvd_or_dvd h₀).resolve_right hpr)).resolve_right hpa
  have h₂ : p ∣ r*(p*t-b) := hk.symm ▸ dvd_mul_of_dvd_right (dvd_neg.mp h₁) Q
  have h₃ := (hp.dvd_or_dvd h₂).resolve_left hpr
  exact dvd_mul_of_dvd_left ((dvd_sub_right (dvd_mul_right p t)).mp h₃) _

end Amplification

end
end
end Complements
