module

public import KloostermanComplements.BoxUnpack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging a function of the four adjacent rows -/

namespace Complements
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectrum

open Shifts Rows Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {h p : ℕ} [NeZero h] [NeZero p] {R T : ℕ}

def reflected {K : Type*} [AddCommGroup K] (m : Tet K) :=
  back m.1.1 (m.1.2-m.1.1) (m.2.1-m.1.1) (m.2.2-m.1.1)

theorem reflected_front {K : Type*} [AddCommGroup K] (x u v w : K) :
    reflected (front x u v w) = back x u v w := by
  simp [reflected,front,tet]

theorem reflected_side {K : Type*} [AddCommGroup K] (m : Tet K) :
    (reflected m).1.2 = m.2.1+m.2.2-m.1.1 := by
  simp only [reflected,back,tet];abel

abbrev FourDraw (h R T : ℕ) := Sample R T × Sample R T × Sample R T × ZMod h

def vertices (d : FourDraw h R T) :=
  front d.2.2.2 (gap d.2.2.1.2:ZMod h) (gap d.2.1.2:ZMod h) (gap d.1.2:ZMod h)

def frameMean (R T : ℕ) (G : Tet (ZMod h) → ℝ) :=
  𝔼 d : FourDraw h R T, G (vertices d)

theorem frame_nn (R T : ℕ) {G : Tet (ZMod h) → ℝ} (hg : ∀ m, 0 ≤ G m) :
    0 ≤ frameMean R T G := expect_nonneg fun _ _ => hg _

omit [NeZero p] in
theorem jump_first (h : ℕ) (θ : ZMod p) (e : Sample R T) :
    (jump h θ e).1 = (gap e.2:ZMod h) := by
  rw [show e = (e.1,e.2) from rfl,jump_eq]

omit [NeZero p] in
theorem frame_eq (R T : ℕ) (θ : ZMod p) (G : Tet (ZMod h) → ℝ) :
    frameMean R T G =
      𝔼 d₃ : Sample R T, 𝔼 d₂ : Sample R T, 𝔼 d₁ : Sample R T, 𝔼 a : ZMod h,
        G (front a (jump h θ d₁).1 (jump h θ d₂).1 (jump h θ d₃).1) := by
  simp only [frameMean,vertices,jump_first,FourDraw,← univ_product_univ,expect_product]

theorem frame_sqrt [NeZero R] [NeZero T]
    {G : Tet (ZMod h) → ℝ} (hg : ∀ m, 0 ≤ G m) :
    frameMean R T (fun m => √(G m)) ≤ √(frameMean R T G) := by
  apply Real.le_sqrt_of_sq_le
  refine (expect_square_le _).trans_eq ?_
  exact expect_congr rfl fun _ _ => sq_sqrt (hg _)

variable {r s t : ℝ}

def aveSum (R T : ℕ) (V : Cylinder h p → ℂ) (r s t : ℝ) (d : Den) :=
  frameMean R T (fun m => joined V m (reflected m) r s t d.1 d.2.1 d.2.2)

def aveMass (R T : ℕ) (V : Cylinder h p → ℂ) (r s t : ℝ) (d : Den) :=
  frameMean R T (fun m => volume V m (reflected m) r s t d.1 d.2.1 d.2.2)

theorem mean_cost [NeZero R] [NeZero T] {C S M N : ℝ} {d : Den}
    (hd : Faces p M N S C r s t d.1 d.2.1 d.2.2) {V : Cylinder h p → ℂ}
    (hv : Localized M N S V) (hu : UnitBound V) :
    aveSum R T V r s t d ≤ cost C S d.1 d.2.1 d.2.2 * √(aveMass R T V r s t d) := by
  let G (m : Tet (ZMod h)) := volume V m (reflected m) r s t d.1 d.2.1 d.2.2
  have he : frameMean R T (fun m => √(G m)) ≤ √(frameMean R T G) :=
    frame_sqrt (fun _ => volume_nn ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hd.nn)
  rw [frameMean,mul_expect]
  exact expect_le_expect fun _ _ => tetra_cs hd hv hu _ _

theorem shifted_mean (hr : Width p r) (hs : Width p s) (ht : Width p t)
    (R T : ℕ) (D E F : ℝ) (θ : ZMod p) (V : Cylinder h p → ℂ) :
    box (tilted h R T θ r D) (tilted h R T θ s E) (tilted h R T θ t F) V ≤
      216*∑ d ∈ denBox D E F, aveSum R T V r s t d := by
  let W (d : Den) (m : Tet (ZMod h)) := joined V m (reflected m) r s t d.1 d.2.1 d.2.2
  have he (d : Den) : aveSum R T V r s t d = 𝔼 k : Sample R T, 𝔼 j : Sample R T,
      𝔼 i : Sample R T, 𝔼 a : ZMod h,
      W d (front a (jump h θ i).1 (jump h θ j).1 (jump h θ k).1) := frame_eq _ _ θ (W d)
  rw [unpack]
  simp_rw [he,← expect_sum_comm,mul_expect]
  refine expect_le_expect fun k _ => expect_le_expect fun j _ =>
    expect_le_expect fun i _ => expect_le_expect fun a _ => ?_
  simp only [W,reflected_front]
  exact fixed_bound hr hs ht _ _ _ _ _ _ _ _ _ _ _

end Spectrum

end
end
end Complements
