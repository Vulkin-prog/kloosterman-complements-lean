module

public import KloostermanComplements.GridDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral lifts of grid nodes and their nearest complements -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

open scoped ComplexConjugate

namespace Grid

variable {T : ℕ} [NeZero T]

abbrev Cell (T : ℕ) := ℤ × ZMod T

def cells (T : ℕ) [NeZero T] (K : ℝ) : Finset (Cell T) := axis K ×ˢ univ

theorem cells_size {K : ℝ} (hk : 1 ≤ K) :
    ((cells T K).card:ℝ) ≤ 3*K*T := by
  rw [cells,card_product,card_univ,ZMod.card,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (axis_size hk) (by positivity)

def label (c : Cell T) : ℤ := (T:ℤ)*c.1 + c.2.val

def center (c : Cell T) : ℝ := c.1 + node c.2

theorem label_real (c : Cell T) : (label c:ℝ) = T * center c := by
  have ht : (0:ℝ) < T := by exact_mod_cast NeZero.pos _
  simp only [label,center,node,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [mul_add,mul_div_cancel₀ _ ht.ne']

theorem label_inj : Function.Injective (label (T := T)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hm := congrArg (fun z : ℤ => (z:ZMod T)) h
  simp [label] at hm
  subst b
  simp only [label,add_left_inj] at h
  have hn : (T:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [mul_left_cancel₀ hn h]

theorem center_bound {K : ℝ} {c : Cell T} (h : c ∈ cells T K) :
    |center c| ≤ K+1 := by
  obtain ⟨ha,hb⟩ := node_bounds c.2
  exact (abs_add_le ..).trans (add_le_add (mem_axis.mp (mem_product.mp h).1)
    (by rw [abs_of_nonneg ha];exact hb.le))

def nearest (c : Cell T) (x : ℝ) : ℤ := c.1 - round (gap c.2 x)

def residual (t : ZMod T) (x : ℝ) := gap t x - (round (gap t x):ℝ)

omit [NeZero T] in
theorem residual_eq (c : Cell T) (x : ℝ) :
    x + nearest c x - center c = residual c.2 x := by
  simp only [nearest,Int.cast_sub,residual,gap,center]
  ring

omit [NeZero T] in
theorem residual_bound (j : ZMod T) (x : ℝ) : |residual j x| ≤ 1/2 :=
  abs_sub_round _

theorem full_range {K : ℝ} {x : ℝ} {m : ℤ} (h : |x + m| ≤ K-2)
    (j : ZMod T) :
    ∃ n ∈ axis K, nearest (n,j) x = m := by
  let c : Cell T := (m+round (gap j x),j)
  have he : nearest c x = m := by simp [c,nearest]
  refine ⟨c.1,mem_axis.mpr ?_,he⟩
  have hh := residual_bound c.2 x
  rw [← residual_eq,he,center] at hh
  obtain ⟨ha,hb⟩ := node_bounds c.2
  rw [abs_le] at hh h ⊢
  constructor <;> linarith

theorem partition {M α : Type*} [AddCommMonoid M] (K : ℝ)
    (F : α → M) (g : ℤ → α) (hg : Function.Injective g) (x : ℝ)
    (hf : ∀ i, F (g i) ≠ 0 → |x+i| ≤ K-2)
    (j : ZMod T) {s : Finset α} (hs : ∀ i, F (g i) ≠ 0 → g i ∈ s)
    (hr : ∀ a ∈ s, F a ≠ 0 → ∃ i, g i = a) :
    ∑ i ∈ s, F i = ∑ n ∈ axis K, F (g (nearest (n,j) x)) := by
  symm
  refine sum_bij_ne_zero (fun n _ _ => g (nearest (n,j) x))
    (fun _ _ h => hs _ h) ?_ ?_ (fun _ _ _ => rfl)
  · intro a _ _ b _ _ he
    simpa [nearest] using hg he
  · intro a ha hi
    obtain ⟨i,rfl⟩ := hr a ha hi
    obtain ⟨n,hn,he⟩ := full_range (hf _ hi) j
    exact ⟨n,hn,by simpa only [he] using hi,congrArg g he⟩

theorem distribute {α : Type*} (T : ℕ) [NeZero T] (K : ℝ)
    (F : α → ℂ) (g : ℤ → α) (hg : Function.Injective g) (x : ℝ)
    (hf : ∀ i, F (g i) ≠ 0 → |x+i| ≤ K-2)
    {s : Finset α} (hs : ∀ i, F (g i) ≠ 0 → g i ∈ s)
    (hr : ∀ a ∈ s, F a ≠ 0 → ∃ i, g i = a) :
    ∑ i ∈ s, F i =
      ∑ c ∈ cells T K, F (g (nearest c x)) * (kernel c.2 x:ℂ) := by
  rw [cells,sum_product,sum_comm (s := axis K)]
  simp_rw [← sum_mul,← partition K F g hg x hf _ hs hr]
  rw [← mul_sum,← Complex.ofReal_sum,mass,Complex.ofReal_one,mul_one]

end Grid

end Columns

end Plane

end
end
end Complements
