module

public import KloostermanComplements.RectangleCS
public import BilinearSampling.CubeScalar
import Mathlib.Tactic.Abel

/-! # Successive independent translations in two groups of coordinates -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Rectangles
open Sampling.Cubes Sampling.Poles
open scoped BigOperators

/-- The first block, prepended to the second one. -/
def front (m : ℕ) : (j : ℕ) → Fin j → Fin (m+j)
  | 0, i => i.elim0
  | j+1, i => (Fin.cons 0 (fun u : Fin j => (front m j u).succ) : Fin (j+1) → Fin (m+(j+1))) i

/-- Where a coordinate of the second block ends up. -/
def back (m : ℕ) : (j : ℕ) → Fin m → Fin (m+j)
  | 0, i => i
  | j+1, i => (back m j i).succ

variable {K : Type*} [AddCommGroup K] {m j : ℕ}

def slides (j : ℕ) (f : K → (Fin m → K) → ℂ) (u : K) (t : Fin (m+j) → K) : ℂ :=
  f (u + ∑ i, t (front m j i)) (fun i => t (back m j i))

theorem slides_zero (f : K → (Fin m → K) → ℂ) (u : K) (t : Fin m → K) :
    slides 0 f u t = f u t := by simp [slides,back]

theorem slides_cons (f : K → (Fin m → K) → ℂ) (u a : K) (t : Fin (m+j) → K) :
    slides (j+1) f u (Fin.cons a t) = slides j f (u+a) t := by
  simp only [slides, Fin.sum_univ_succ, front, back, Fin.cons_zero, Fin.cons_succ, add_assoc]

def vary (f : K → (Fin m → K) → ℂ) (d x : K) (z : Fin m → K) :=
  f x z * star (f (x+d) z)

theorem tail_slide (f : K → (Fin m → K) → ℂ) (u a b : K) :
    boxTailPhase (slides (j+1) f u) a b = slides j (vary f (b-a)) (u+a) := by
  funext t
  rw [boxTailPhase, slides_cons, slides_cons]
  simp only [slides,vary]
  rw [show u + a + (∑ i, t (front m j i)) + (b-a) =
      u + b + ∑ i, t (front m j i) by abel]

variable [Fintype K]

theorem step_average (u : K) (f : K → K → ℂ) :
    (𝔼 a, 𝔼 b, f (b-a) (u+a)) = 𝔼 d, 𝔼 x, f d x := by
  calc
    _ = 𝔼 a, 𝔼 d, f d (u+a) := by
      refine expect_congr rfl fun a _ => ?_
      exact Fintype.expect_equiv (Equiv.subRight a) _ _ (fun b => rfl)
    _ = _ := by
      rw [expect_comm]
      exact expect_congr rfl fun d _ => expect_translate (f d) u

theorem slide_step (f : K → (Fin m → K) → ℂ) (u : K) :
    boxPhaseMoment (m+(j+1)) (slides (j+1) f u) =
    𝔼 d, 𝔼 x, boxPhaseMoment (m+j) (slides j (vary f d) x) := by
  change boxPhaseMoment (m+j+1) (slides (j+1) f u) = _
  rw [boxPhaseMoment_succ]
  simp only [tail_slide]
  exact step_average u (fun d x => boxPhaseMoment (m+j) (slides j (vary f d) x))

def stripe (f : K → (Fin m → K) → ℂ) (h : Fin j → K) (x : K) (z : Fin m → K) : ℂ :=
  mixedCubeProduct (fun _ x => f x z) h x

omit [Fintype K] in
theorem stripe_cons (f : K → (Fin m → K) → ℂ) (h : Fin j → K) (x d : K) :
    stripe f (Fin.cons d h) x = stripe (vary f d) h x := by
  funext z
  rw [stripe, stripe, mixedCubeProduct_cons]
  exact (mixedCubeProduct_crossDerivative (fun _ x => f x z) (fun _ x => f x z) d h x).symm

theorem slide_average (j : ℕ) (f : K → (Fin m → K) → ℂ) :
    (𝔼 u, boxPhaseMoment (m+j) (slides j f u)) =
    𝔼 h : Fin j → K, 𝔼 x, boxPhaseMoment m (stripe f h x) := by
  induction j generalizing f with
  | zero =>
    simp only [show ∀ x, slides 0 f x = f x from fun x => funext (slides_zero f x),
      show ∀ (h : Fin 0 → K) x, stripe f h x = f x from
        fun h x => funext fun z => by simp [stripe], Fintype.expect_const]
    rfl
  | succ j ih =>
    simp only [slide_step, Fintype.expect_const]
    rw [expect_fin_cons (fun h : Fin (j+1) → K => 𝔼 x, boxPhaseMoment m (stripe f h x))]
    simp_rw [stripe_cons]
    exact expect_congr rfl fun d _ => ih (vary f d)

theorem slide_cubes (hj : 0 < j) (f : K → (Fin m → K) → ℂ) (u : K) :
    boxPhaseMoment (m+j) (slides j f u) =
    𝔼 h : Fin j → K, 𝔼 x, boxPhaseMoment m (stripe f h x) := by
  rw [← slide_average]
  cases j with
  | zero => omega
  | succ j => simp only [slide_step, Fintype.expect_const]

end Rectangles

end
end
end Complements
