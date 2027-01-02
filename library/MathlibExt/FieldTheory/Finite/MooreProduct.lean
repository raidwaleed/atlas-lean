/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Moore determinants and subspace polynomials

Expand the determinant in its last variable. Over the polynomial ring in the other
variables the distinct linear combinations account for all its roots. Specializing this
identity gives a factorization even when the target algebra has zero divisors.
-/

open Finset Matrix Polynomial

namespace MathlibExt

variable {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]

private def moore (q : ℕ) (x : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  of fun i j ↦ x i ^ (q ^ j.val)

private lemma map_moore (f : A →+* B) (q : ℕ) (x : Fin n → A) :
    f (moore q x).det = (moore q (f ∘ x)).det := by
  rw [f.map_det]
  congr 1
  ext i j
  exact map_pow f _ _

private lemma map_moore_snoc (f : A →+* B) (q : ℕ) (x : Fin n → A) (z : A) :
    f (moore q (Fin.snoc x z)).det = (moore q (Fin.snoc (f ∘ x) (f z))).det := by
  rw [map_moore, Fin.comp_snoc]

variable (K : Type*) [Field K] [Fintype K] [Algebra K A]

local notation "q" => Fintype.card K

-- A relation on the inputs gives the same relation on every Frobenius column.
private lemma independent_of_moore_ne_zero [IsDomain A] {x : Fin n → A}
    (h : (moore q x).det ≠ 0) : LinearIndependent K x := by
  refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
  have hc (j : ℕ) : ∑ i, a i • (x i ^ (q ^ j)) = 0 := by
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      have ht := congrArg (FiniteField.frobeniusAlgHom K A) ih
      simpa only [map_sum, map_smul, map_zero, FiniteField.frobeniusAlgHom_apply,
        pow_succ, pow_mul] using ht
  have hr : ∑ i, algebraMap K A (a i) • (moore q x).row i = 0 := by
    funext j
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply, row_apply, moore, of_apply, smul_eq_mul,
      Pi.zero_apply, Algebra.smul_def] using hc j.val
  have hrow : LinearIndependent A (moore q x).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := moore q x) h
  rw [Fintype.linearIndependent_iff] at hrow
  have hz := hrow (fun i ↦ algebraMap K A (a i)) hr i
  exact (algebraMap K A).injective (hz.trans (map_zero _).symm)

-- In degrees at least q^n only the last cofactor can contribute.
omit [Algebra K A] in
private lemma moore_coeff (x : Fin n → A) (d : ℕ) (hd : q ^ n ≤ d) :
    (moore q (Fin.snoc (C ∘ x) (X : A[X]))).det.coeff d =
      if d = q ^ n then (moore q x).det else 0 := by
  let M := moore q (Fin.snoc (C ∘ x) (X : A[X]))
  let N (j : Fin (n + 1)) := of fun i l : Fin n ↦ x i ^ (q ^ (j.succAbove l).val)
  have hminor (j : Fin (n + 1)) :
      (M.submatrix (Fin.last n).succAbove j.succAbove).det = C (N j).det := by
    rw [C.map_det]
    congr 1
    apply Matrix.ext
    intro i l
    change M ((Fin.last n).succAbove i) (j.succAbove l) = C (N j i l)
    simp [M, N, moore]
  change M.det.coeff d = _
  rw [det_succ_row M (Fin.last n), finsetSum_coeff, sum_eq_single (Fin.last n)]
  · have hn : N (Fin.last n) = moore q x := by ext; simp [N, moore]
    rw [hminor, hn, Fin.val_last, pow_add, pow_mul_pow_eq_one n (by simp), one_mul,
      coeff_mul_C]
    simp [M, moore, coeff_X_pow, ite_mul]
  · intro j _ hj
    have hj' : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hj
    have hlt := (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K))
      (show j.val < n from hj')).trans_le hd
    rw [hminor, coeff_mul_C, ← map_one (C : A →+* A[X]), ← map_neg, ← map_pow, coeff_C_mul]
    simp [M, moore, coeff_X_pow, hlt.ne']
  · simp

private lemma moore_poly [IsDomain A] (x : Fin n → A) (hx : LinearIndependent K x) :
    (moore q (Fin.snoc (C ∘ x) (X : A[X]))).det =
      C (moore q x).det * ∏ a : Fin n → K, (X - C (∑ i, a i • x i)) := by
  let v := Fintype.linearCombination K x
  have hinj : Function.Injective v := linearIndependent_iff_injective_fintypeLinearCombination.mp hx
  apply eq_of_degree_sub_lt_of_eval_index_eq univ hinj.injOn
  · let P := ∏ a : Fin n → K, (X - C (v a))
    have hdeg : P.natDegree = q ^ n := by
      rw [natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C (v a))]
      simp
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, degree_lt_iff_coeff_zero]
    intro d hd
    rw [coeff_sub, moore_coeff K x d hd, coeff_C_mul, sub_eq_zero]
    change (if d = q ^ n then (moore q x).det else 0) = (moore q x).det * P.coeff d
    rcases hd.eq_or_lt with he | hlt
    · rw [← he, ite_eq_left rfl, ← hdeg, (monic_prod_X_sub_C v univ).coeff_natDegree, mul_one]
    · rw [ite_eq_right hlt.ne', coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), mul_zero]
  · intro a ha
    have hd : (moore q (Fin.snoc x (v a))).det = 0 := by
      by_contra h
      have hi := independent_of_moore_ne_zero K h
      have hs : ∑ i, (Fin.snoc a (-1) : Fin (n + 1) → K) i •
          (Fin.snoc x (v a) : Fin (n + 1) → A) i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [v, Fintype.linearCombination_apply]
      have hz := Fintype.linearIndependent_iff.mp hi _ hs (Fin.last n)
      simp at hz
    have hP : (∏ b : Fin n → K, (X - C (∑ i, b i • x i))).eval (v a) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero ha (by rw [eval_sub, eval_X, eval_C]; exact sub_self (v a))
    rw [eval_mul, hP, mul_zero, ← coe_evalRingHom, map_moore_snoc]
    simpa [Function.comp_def] using hd

-- Prove the recursion with independent indeterminates and then specialize all entries.
private lemma moore_snoc (x : Fin n → A) (z : A) :
    (moore q (Fin.snoc x z)).det =
      (moore q x).det * ∏ a : Fin n → K, (z - ∑ i, a i • x i) := by
  let g : MvPolynomial (Fin n) K →ₐ[K] A := MvPolynomial.aeval x
  let f := eval₂RingHom g.toRingHom z
  have hC (p : MvPolynomial (Fin n) K) : f (C p) = g p := eval₂_C _ _
  have hX : f X = z := eval₂_X _ _
  have hv : f ∘ C ∘ MvPolynomial.X = x := by
    funext i
    exact (hC _).trans (MvPolynomial.aeval_X x i)
  have hd : g (moore q MvPolynomial.X).det = (moore q x).det := by
    change g.toRingHom _ = _
    rw [map_moore]
    simp [g, Function.comp_def]
  have h := congrArg f (moore_poly K _ (MvPolynomial.linearIndependent_X (Fin n) K))
  rw [map_moore_snoc, hv, hX, map_mul, hC, hd, map_prod] at h
  simpa only [map_sub, hX, hC, map_sum, map_smul, g, MvPolynomial.aeval_X] using h

private abbrev lastOne {F : Type*} [Zero F] [One F] (a : Fin n → F) : Prop :=
  ∃ i, a i = 1 ∧ ∀ j, i < j → a j = 0

omit [Fintype K] in
private lemma lastOne_snoc (a : Fin n → K) (c : K) :
    lastOne (Fin.snoc a c : Fin (n + 1) → K) ↔ (lastOne a ∧ c = 0) ∨ c = 1 := by
  simp [lastOne, Fin.exists_fin_succ', Fin.forall_fin_succ', Fin.castSucc_lt_last,
    not_lt_of_ge (Fin.le_last _), ← and_assoc, exists_and_right]

-- A normalized final coordinate is either zero, retaining the old pivot, or one,
-- allowing the earlier coefficients to range freely.
open Classical in
private lemma prod_lastOne_snoc (x : Fin n → A) (z : A) :
    (∏ a : Fin (n + 1) → K with lastOne a,
      ∑ i, a i • (Fin.snoc x z : Fin (n + 1) → A) i) =
      (∏ a : Fin n → K with lastOne a, ∑ i, a i • x i) *
      ∏ a : Fin n → K, (z - ∑ i, a i • x i) := by
  rw [prod_filter, ← Equiv.prod_comp (Fin.snocEquiv (n := n) (fun _ ↦ K)),
    Fintype.prod_prod_type_right, prod_filter, ← Equiv.prod_comp (Equiv.neg (Fin n → K))
      (fun a ↦ z - ∑ i, a i • x i), ← prod_mul_distrib]
  refine prod_congr rfl fun a _ ↦ ?_
  let v := ∑ i, a i • x i
  have h (c : K) : (if lastOne (Fin.snoc a c : Fin (n + 1) → K) then v + c • z else 1) =
      (if c = 0 then (if lastOne a then v else 1) else 1) * (if c = 1 then v + z else 1) := by
    by_cases hc : c = 0
    · simp [hc, lastOne_snoc]
    · by_cases hc' : c = 1 <;> simp [hc, hc', lastOne_snoc]
  dsimp only [v] at h
  simp only [Fin.snocEquiv_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    h, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte, Equiv.neg_apply, Pi.neg_apply,
    neg_smul, sum_neg_distrib, sub_neg_eq_add]
  rw [add_comm z]

open Classical in
private lemma moore_prod (x : Fin n → A) :
    (moore q x).det = ∏ a : Fin n → K with lastOne a, ∑ i, a i • x i := by
  induction n with
  | zero =>
    have he : univ.filter (fun a : Fin 0 → K ↦ lastOne a) = ∅ := by ext; simp [lastOne]
    rw [det_isEmpty, he, prod_empty]
  | succ n ih =>
    induction x using Fin.snocCases with
    | snoc x z => rw [moore_snoc K, ih, prod_lastOne_snoc]

private lemma moore_ne_zero [IsDomain A] (x : Fin n → A) (hx : LinearIndependent K x) :
    (moore q x).det ≠ 0 := by
  classical
  rw [moore_prod K, prod_ne_zero_iff]
  intro a ha hz
  obtain ⟨i, hi, _⟩ := (mem_filter.mp ha).2
  exact one_ne_zero (hi.symm.trans (Fintype.linearIndependent_iff.mp hx a hz i))

-- Each pair of indices is inverted exactly once by reversal.
private lemma sign_reversal (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, ← sum_range_id, ← Fin.sum_univ_eq_sum_range,
    ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_ite_of_false (fun i hi ↦ ?_), prod_const, Fin.card_Iio]
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
  exact (mem_Iio.mp hi).not_gt

open Classical in
private lemma moore_first (x : Fin n → A) :
    (∏ a ∈ univ.filter (fun a : Fin n → K ↦ ∃ i, a i = 1 ∧ ∀ j, j < i → a j = 0),
      ∑ i, a i • x i) = (-1 : A) ^ (n * (n - 1) / 2) * (moore q x).det := by
  calc
    _ = (moore q (x ∘ Fin.rev)).det := by
      rw [moore_prod K]
      refine prod_equiv (Fin.revPerm.arrowCongr (Equiv.refl K)) ?_ ?_
      · intro a
        simp only [mem_filter, mem_univ, true_and, lastOne, Equiv.arrowCongr_apply,
          Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply, Equiv.refl_apply]
        constructor
        · rintro ⟨i, hi, hz⟩
          exact ⟨i.rev, by simpa, fun j h ↦ hz j.rev (Fin.rev_lt_iff.mp h)⟩
        · rintro ⟨i, hi, hz⟩
          exact ⟨i.rev, hi, fun j h ↦ by simpa using hz j.rev (Fin.lt_rev_iff.mpr h)⟩
      · intro a _
        exact (Equiv.sum_comp Fin.revPerm (fun i ↦ a i • x i)).symm
    _ = _ := by
      change ((moore q x).submatrix Fin.revPerm id).det = _
      rw [det_permute, sign_reversal]
      simp

variable {K}

open Classical in
/-- For a finite field `K` of order $q$ and any commutative `K`-algebra `A`, the Moore
matrix of $n ≥ 1$ elements has entries $x_i^{q^j}$ with indices starting at zero. Its
determinant is the product of the linear forms whose last nonzero coefficient is one.
Normalizing the first nonzero coefficient instead multiplies this determinant by
$(-1)^{n(n-1)/2}$. If `A` is a domain, vanishing is equivalent to linear dependence
over `K`. The positive size restricts the statement to nonempty families; the formulas
also hold for the empty family. -/
public theorem moore_det_normalized_vectors (n : ℕ) (_hn : 1 ≤ n) (x : Fin n → A) :
    let D := (of fun i j : Fin n ↦ x i ^ (Fintype.card K ^ j.val)).det
    let v := fun a : Fin n → K ↦ ∑ i, algebraMap K A (a i) * x i
    let S := univ.filter (fun a : Fin n → K ↦ ∃ i, a i = 1 ∧ ∀ j, i < j → a j = 0)
    let T := univ.filter (fun a : Fin n → K ↦ ∃ i, a i = 1 ∧ ∀ j, j < i → a j = 0)
    D = (∏ a ∈ S, v a) ∧ (∏ a ∈ T, v a) = (-1 : A) ^ (n * (n - 1) / 2) * D ∧
      (IsDomain A → (D = 0 ↔ ¬LinearIndependent K x)) := by
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · simpa only [moore, lastOne, Algebra.smul_def] using moore_prod K x
  · simpa only [moore, Algebra.smul_def] using moore_first K x
  · exact ⟨fun hz hx ↦ moore_ne_zero K x hx hz,
      fun h ↦ Classical.byContradiction fun hd ↦ h (independent_of_moore_ne_zero K (x := x) hd)⟩

/-- Let `V` have an ordered basis of size `n` in a commutative algebra `A` over a finite
field `K`. Appending `X` after the constant basis elements gives a Moore determinant `U`
equal to the constant Moore determinant `D` times the product of $X-v$ over `V`, indexed
once by each coefficient tuple. No cancellation is needed for this equality. If `D` is
nonzero and not a zero divisor, the product is the unique exact quotient; regularity
alone suffices for uniqueness. In a domain `D` is nonzero. In dimension zero `D` is one
and the product is `X`. -/
public theorem moore_subspace_polynomial (n : ℕ) (V : Submodule K A)
    (b : Module.Basis (Fin n) K V) :
    let x := fun i ↦ (b i : A)
    let D := (of fun i j : Fin n ↦ x i ^ (Fintype.card K ^ j.val)).det
    let y := fun i : Fin (n + 1) ↦ if h : i.val < n then C (x ⟨i.val, h⟩) else (X : A[X])
    let U := (of fun i j : Fin (n + 1) ↦ y i ^ (Fintype.card K ^ j.val)).det
    let P := ∏ a : Fin n → K, (X - C (∑ i, algebraMap K A (a i) * x i))
    U = C D * P ∧ (∀ Q : A[X], D ≠ 0 → (∀ z, D * z = 0 → z = 0) → U = C D * Q → Q = P) ∧
      (IsDomain A → D ≠ 0) ∧ (n = 0 → D = 1 ∧ P = X) := by
  intro x D y U P
  have hy : y = Fin.snoc (C ∘ x) X := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [y]
  have h : U = C D * P := by
    change (moore q y).det = C (moore q x).det * _
    rw [hy, moore_prod K, prod_lastOne_snoc, ← moore_prod K, map_moore]
    congr 1
    refine prod_congr rfl fun a _ ↦ ?_
    simp only [Function.comp_apply, smul_C, map_sum, ← Algebra.smul_def]
  refine ⟨h, ?_, ?_, ?_⟩
  · intro Q _hD hreg hQ
    ext d
    apply sub_eq_zero.mp
    apply hreg
    rw [mul_sub, ← coeff_C_mul, ← coeff_C_mul, ← hQ, ← h, sub_self]
  · intro _
    exact moore_ne_zero K x (b.linearIndependent.map' V.subtype V.ker_subtype)
  · rintro rfl
    exact ⟨det_isEmpty, by simp [P]⟩

end MathlibExt
