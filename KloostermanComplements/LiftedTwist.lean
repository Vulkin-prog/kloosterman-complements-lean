module

public import KloostermanComplements.CommonWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A coherent inverse resolves the phase even when the two moduli have common factors -/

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

def target (a : ℤ) (q : ℕ) := (a:ZMod q).val

theorem target_coe [NeZero q] (a : ℤ) : (target a q:ZMod q) = a :=
  ZMod.natCast_zmod_val _

theorem target_unit [NeZero q] (ha : IsCoprime (q:ℤ) a) : (target a q).Coprime q := by
  rw [← ZMod.isUnit_iff_coprime,target_coe]
  obtain ⟨i,j,h⟩ := ha
  have he := congrArg (fun x : ℤ => (x:ZMod q)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    mul_zero,zero_add,Int.cast_one] at he
  exact ⟨⟨_,_,(mul_comm _ _).trans he,he⟩,rfl⟩

def vector (q n : ℕ) : Point := (q,n)

theorem primitive_vector : primitive (vector q n) ↔ n.Coprime q := by
  rw [primitive,Int.isCoprime_iff_gcd_eq_one,vector,Int.gcd_natCast_natCast,Nat.gcd_comm]

theorem inverse_of_det (hn : n.Coprime q) (he : det (vector q n) y = -1) :
    (n:ZMod q)⁻¹ = y.1 := by
  have h := congrArg (fun x : ℤ => (x:ZMod q)) he
  simp only [det,vector,Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,
    zero_mul,zero_sub,Int.cast_neg,Int.cast_one,neg_inj] at h
  calc
    _ = (n:ZMod q)⁻¹ * (n * (y.1:ZMod q)) := by rw [h,mul_one]
    _ = _ := by
      rw [← mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hn),one_mul]

def residueWeight (a h : ℤ) (ω : Residue d → Residue d) (u : Residue d) :=
  ch d ((a:ZMod d)*h*(ω u).1)

theorem residueWeight_one [NeZero d] (a h : ℤ) (ω : Residue d → Residue d)
    (u : Residue d) : ‖residueWeight a h ω u‖ ≤ 1 := by
  rw [residueWeight,FreeNumerator.ch_std]
  exact (AddChar.norm_apply _ _).le

theorem lift_phase [NeZero q] [NeZero d] (hn : n.Coprime q) (he : det (vector q n) y = -1)
    (hw : red d y = ω (red d (vector q n))) (hj : gap q d h j = e) (a : ℤ) :
    mainTerm q (target a q) n j =
      residueWeight a h ω (red d (vector q n)) *
      additive (((a*e:ℤ):ℝ)/d*((y.1:ℝ)/q)) := by
  rw [mainTerm,recPhase,ite_eq_left hn,target_coe,inverse_of_det hn he,
    ← lifted_cast q d h j,← Int.cast_mul,← Int.cast_mul,FreeNumerator.ch_std,additive_iff_char,
    residueWeight,← hw]
  change _ = ch d ((a:ZMod d)*h*(y.1:ZMod d)) * _
  rw [← Int.cast_mul,← Int.cast_mul,FreeNumerator.ch_std,additive_iff_char,← additive_add,
    ← hj,gap]
  congr 1
  push_cast
  have := NeZero.pos q
  have := NeZero.pos d
  field_simp
  ring

end Central

end
end
end Complements
