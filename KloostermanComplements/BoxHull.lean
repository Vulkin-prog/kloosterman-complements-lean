module

public import KloostermanComplements.BoxSides

/-! # Recovering an interval from the support of a rough factor -/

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

/-- The nonzero values of H on the integer interval (l,U]. -/
def sifted (x : ℝ) (l U : ℕ) :=
  (Ioc l U).filter (fun n => 1 < n ∧ IsRoughGt (bpZ x) n)

/-- A missing factor is represented by the singleton {1}. -/
def Factor (x : ℝ) (I : Finset ℕ) : Prop :=
  I = {1} ∨ ∃ l U : ℕ, I = sifted x l U

/-- Only triples in the support must satisfy the product condition. -/
def Interior (x : ℝ) (I J K : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K,
    x < ((i*j*k : ℕ):ℝ) ∧ ((i*j*k : ℕ):ℝ) ≤ 2*x

lemma Interior.rotate (hi : Interior x I J K) : Interior x J K I := by
  intro j hj k hk i hi'
  rw [mul_comm _ i,← mul_assoc]
  exact hi i hi' j hj k hk

lemma Interior.spread (hi : Interior x I J K) (hj : J.Nonempty) (hk : K.Nonempty)
    (hx : 0 < x) (hi₁ : i ∈ I) (hi₂ : j ∈ I) : (j:ℝ) < 2 * i := by
  obtain ⟨u,hu⟩ := hj
  obtain ⟨v,hv⟩ := hk
  have h₁ := (hi i hi₁ u hu v hv).1
  have h₂ := (hi j hi₂ u hu v hv).2
  rw [mul_assoc,Nat.cast_mul] at h₁ h₂
  have h : 0 < ((u*v:ℕ):ℝ) := pos_of_mul_pos_right (hx.trans h₁) (Nat.cast_nonneg _)
  apply lt_of_mul_lt_mul_right _ h.le
  rw [mul_assoc]
  linarith only [h₁,h₂]

structure Hull (x : ℝ) (I : Finset ℕ) (P : Side) : Prop where
  valid : P.Valid x
  support : P.set.filter (IsRoughGt (bpZ x)) = I
  bracket : ∀ i ∈ P.set, ∃ l ∈ I, ∃ U ∈ I, l ≤ i ∧ i ≤ U

lemma Factor.hull (hf : Factor x I) (hx : 1 ≤ x) (hI : I.Nonempty)
    (hs : ∀ {i j : ℕ}, i ∈ I → j ∈ I → (j:ℝ) < 2*i) :
    ∃ P : Side, Hull x I P := by
  rcases hf with rfl | ⟨l,U,rfl⟩
  · have h1 : IsRoughGt (bpZ x) 1 :=
      fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    refine ⟨pad,pad_valid x,?_,?_⟩
    · simp [h1]
    · intro i hi
      have := pad_set ▸ hi
      exact ⟨i,this,i,this,le_rfl,le_rfl⟩
  let m := (sifted x l U).min' hI
  let n := (sifted x l U).max' hI
  have hm : m ∈ sifted x l U := min'_mem _ _
  have hn : n ∈ sifted x l U := max'_mem _ _
  obtain ⟨hm',hm1,hr⟩ := mem_filter.mp hm
  have hz : bpZ x < (m:ℝ) :=
    (hr _ (Nat.minFac_prime (ne_of_gt hm1)) (Nat.minFac_dvd m)).trans_le
      (Nat.cast_le.mpr (Nat.minFac_le (by omega : 0 < m)))
  let t := max (bpZ x) ((n:ℝ)/2)
  have ht : t < (m:ℝ) := max_lt hz (by linarith only [hs hm hn])
  have ht1 : 1 ≤ t := le_trans
    (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 4/25)) (le_max_left _ _)
  have hmn : m ≤ n := le_max' _ _ hm
  refine ⟨⟨t,m-1,n⟩,⟨ht1,by dsimp; omega,.inr ⟨le_max_left _ _,?_,?_⟩⟩,?_,?_⟩
  · have h := (Nat.floor_lt' (by omega : m ≠ 0)).mpr ht
    dsimp only
    omega
  · exact Nat.le_floor (by
      change (n:ℝ) ≤ 2*t
      linarith only [show (n:ℝ)/2 ≤ t from le_max_right _ _])
  · ext i
    change i ∈ (Ioc (m-1) n).filter (IsRoughGt (bpZ x)) ↔ i ∈ sifted x l U
    constructor
    · intro hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have hml := (mem_Ioc.mp hm').1
      have hnu := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu.trans hnu⟩,by omega,hi'⟩
    · intro hi
      have hmi : m ≤ i := min'_le _ _ hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_max' _ _ hi⟩,(mem_filter.mp hi).2.2⟩
  · intro i hi
    have hh : m-1 < i ∧ i ≤ n := mem_Ioc.mp hi
    exact ⟨m,hm,n,hn,by omega,hh.2⟩

variable {P T Z : Side}

lemma Interior.full (hi : Interior x I J K) (hp : Hull x I P) (ht : Hull x J T)
    (hz : Hull x K Z) : Box x P T Z := by
  refine ⟨hp.valid,ht.valid,hz.valid,fun i hi' j hj' k hk' => ?_⟩
  obtain ⟨l,hl,L,hL,hil,hiu⟩ := hp.bracket i hi'
  obtain ⟨m,hm,M,hM,hjl,hju⟩ := ht.bracket j hj'
  obtain ⟨n,hn,N,hN,hkl,hku⟩ := hz.bracket k hk'
  exact ⟨(hi _ hl _ hm _ hn).1.trans_le (by gcongr),
    le_trans (by gcongr) (hi _ hL _ hM _ hN).2⟩

/-- The sum of the absolute discrepancies on the Cartesian product. -/
def discrepancy (a : ℤ) (S I J K : Finset ℕ) :=
  ∑ q ∈ S, |∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, Δ a q (i*j*k)|

lemma Hull.volume (hp : Hull x I P) (ht : Hull x J T) (hz : Hull x K Z) :
    vol a q P.set T.set Z.set (original x) (original x) (original x) =
    ((∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, Δ a q (i*j*k) : ℝ):ℂ) := by
  rw [← hp.support,← ht.support,← hz.support]
  simp only [vol,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,sum_filter,original,initial,weight]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : IsRoughGt (bpZ x) i
  · simp only [hi,↓reduceIte,one_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : IsRoughGt (bpZ x) j
    · simp [hj]
    · simp [hj]
  · simp [hi]

lemma Hull.actual (hp : Hull x I P) (ht : Hull x J T) (hz : Hull x K Z) :
    discrepancy a S I J K =
      total a S P.set T.set Z.set (original x) (original x) (original x) := by
  simp only [total,discrepancy,hp.volume ht hz,Complex.norm_real,Real.norm_eq_abs]

lemma discrepancy_sub (hs : S ⊆ I) (J K L : Finset ℕ) :
    discrepancy a S J K L ≤ discrepancy a I J K L :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)

end
end Complements.RoughBox
