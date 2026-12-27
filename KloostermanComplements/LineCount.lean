module

public import KloostermanComplements.DirectionsMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the integer points which reduce onto a specified line -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

variable {p : ℕ} {S : ℝ} {a b : ℤ}

theorem cell_bound [NeZero p] (hS : (p:ℝ) ≤ S) (ha : |(a:ℝ)| ≤ S) :
    |((a/p:ℤ):ℝ)| ≤ 2*S/p := by
  let m := (a / p : ℤ)
  have hp : (0:ℤ) < p := by exact_mod_cast NeZero.pos p
  have hp' : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have eq : (m:ℝ)*p + ((a%p:ℤ):ℝ) = a := by
    exact_mod_cast Int.ediv_mul_add_emod a (p:ℤ)
  have hb : ((a%p:ℤ):ℝ) < p := by exact_mod_cast Int.emod_lt_of_pos a hp
  have hc : (0:ℝ) ≤ ((a%p:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hp.ne'
  change |(m:ℝ)| ≤ _
  rw [le_div_iff₀ hp', show |(m:ℝ)| * p = |(m:ℝ)*p| by rw [abs_mul,abs_of_pos hp']]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ha]

theorem cell_injective (ha : a / (p:ℤ) = b / (p:ℤ)) (hb : (a:ZMod p) = b) : a = b := by
  have h : a % p = b % (p:ℤ) := (ZMod.intCast_eq_intCast_iff a b p).mp hb
  calc
    _ = a / p * p + a % p := (Int.ediv_mul_add_emod _ _).symm
    _ = _ := by rw [ha,h,Int.ediv_mul_add_emod]

theorem line_count [Fact p.Prime] (hS : (p:ℝ) ≤ S) {x : Point} (hx : red p x ≠ 0)
    {s : Finset Point} (hs : s ⊆ square S) (hl : ∀ y ∈ s, y ∈ line p x) :
    (s.card:ℝ) ≤ 36*S^2/p := by
  let t := (univ : Finset (ZMod p)).image (fun c => c • red p x)
  let code (y : Point) := (red p y,(y.1/(p:ℤ), y.2/(p:ℤ)))
  have ht : t.card ≤ p := card_image_le.trans (by rw [card_univ, ZMod.card])
  have hmap : Set.MapsTo code (s:Set Point) ↑(t ×ˢ square (2*S/p)) := by
    intro y hy
    obtain ⟨c,hc⟩ := proportional hx (hl y hy)
    obtain ⟨h₁,h₂⟩ := mem_square.mp (hs hy)
    exact mem_product.mpr ⟨mem_image.mpr ⟨c,mem_univ _,hc.symm⟩,
      mem_square.mpr ⟨cell_bound hS h₁,cell_bound hS h₂⟩⟩
  have hi : Function.Injective code := by
    intro y z he
    obtain ⟨he,hq⟩ := Prod.mk.inj he
    exact Prod.ext (cell_injective (congrArg Prod.fst hq) (congrArg Prod.fst he))
      (cell_injective (congrArg Prod.snd hq) (congrArg Prod.snd he))
  have hcard := card_le_card_of_injOn code hmap hi.injOn
  rw [card_product] at hcard
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : 1 ≤ 2*S/p := (le_div_iff₀ hp).mpr (by linarith)
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul (Nat.cast_le.mpr ht) (square_size hb) (by positivity)
    (by positivity)).trans_eq (by field_simp; ring)

end Plane

end
end
end Complements
