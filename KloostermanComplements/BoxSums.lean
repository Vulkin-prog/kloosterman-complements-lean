module

public import KloostermanComplements.BoxClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sums over three intervals and changes of one factor -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace RoughBox
open Filter
open scoped BigOperators

variable {a : ℤ} {q m n i j N d : ℕ} {S I J K : Finset ℕ}
    {X Q x y t u v δ A B C D H e b z : ℝ}
variable {f g h f' g' h' : ℕ → ℂ}

def vol (a : ℤ) (q : ℕ) (I J K : Finset ℕ) (f g h : ℕ → ℂ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f i * g j * h k * weight a q (i*j*k)

def total (a : ℤ) (S I J K : Finset ℕ) (f g h : ℕ → ℂ) : ℝ :=
  ∑ q ∈ S, ‖vol a q I J K f g h‖

lemma rotate :
    vol a q I J K f g h = vol a q J K I g h f := by
  unfold vol
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [show i*j*k = j*k*i by ring]
  ring

lemma swap :
    vol a q I J K f g h = vol a q J I K g f h := by
  unfold vol
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm i j, mul_comm (f i) (g j)]

lemma total_rotate :
    total a S I J K f g h = total a S J K I g h f :=
  sum_congr rfl fun _ _ => congrArg (fun z : ℂ => ‖z‖) rotate

lemma total_swap :
    total a S I J K f g h = total a S J I K g f h :=
  sum_congr rfl fun _ _ => congrArg (fun z : ℂ => ‖z‖) swap

lemma sub_first : vol a q I J K (f - f') g h =
    vol a q I J K f g h - vol a q I J K f' g h := by
  simp only [vol,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma replace_first : total a S I J K f g h ≤
    total a S I J K (f' - f) g h + total a S I J K f' g h := by
  rw [total,total,total,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [sub_first, norm_sub_rev]
  exact norm_le_norm_sub_add _ _

lemma replace_three : total a S I J K f g h ≤
    total a S I J K (f' - f) g h + total a S J K I (g' - g) h f' +
    total a S K I J (h' - h) f' g' + total a S I J K f' g' h' := by
  have h₁ := replace_first (a:=a) (S:=S) (I:=I) (J:=J) (K:=K) (f:=f) (g:=g) (h:=h) (f':=f')
  have h₂ := replace_first (a:=a) (S:=S) (I:=J) (J:=K) (K:=I) (f:=g) (g:=h) (h:=f') (f':=g')
  have h₃ := replace_first (a:=a) (S:=S) (I:=K) (J:=I) (K:=J) (f:=h) (g:=f') (h:=g') (f':=h')
  rw [total_rotate (f:=f')] at h₁
  rw [total_rotate (f:=g')] at h₂
  rw [total_rotate (f:=h')] at h₃
  linarith

lemma total_zero_first (hf : ∀ i ∈ I, f i = 0) : total a S I J K f g h = 0 := by
  refine sum_eq_zero fun q _ => ?_
  apply norm_eq_zero.mpr
  exact sum_eq_zero fun i hi => by simp [hf i hi]

lemma vol_congr (hf : ∀ i ∈ I, f i = f' i) (hg : ∀ j ∈ J, g j = g' j)
    (hh : ∀ k ∈ K, h k = h' k) : vol a q I J K f g h = vol a q I J K f' g' h' := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [hf i hi,hg j hj,hh k hk]

end RoughBox

end
end
end Complements
