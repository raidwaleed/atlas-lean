/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

public import MathlibExt.Algebra.MvPolynomial.PDeriv
import MathlibExt.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Mixed characteristic polynomials

This file defines the determinant polynomial and mixed characteristic polynomial used in the
Marcus--Spielman--Srivastava proof of the Kadison--Singer paving theorem.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

open Polynomial

private lemma detLinear_sum_smul {n ι R : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] [CommRing R]
    (B : Matrix n n R) (a : ι → R) (A : ι → Matrix n n R) :
    detLinear B (∑ i, a i • A i) = ∑ i, a i * detLinear B (A i) := by
  let L : Matrix n n R →ₗ[R] R :=
    { toFun := detLinear B
      map_add' := detLinear_add B
      map_smul' := fun a A ↦ detLinear_smul B A a }
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_smul L (a i) (A i))

end Matrix

namespace MathlibExt.Analysis.CStarAlgebra.KadisonSinger

open MvPolynomial

/-- For every list `is` of indices in a type `σ`, the operator `mixedDifferential is` on
polynomials over `ℂ` in the variables `σ` is given by a `ℂ`-linear map. -/
private lemma exists_mixedDifferential_linear {σ : Type*} (is : List σ) :
    ∃ L : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ, ∀ p, mixedDifferential is p = L p := by
  induction is with
  | nil => exact ⟨LinearMap.id, fun _ ↦ rfl⟩
  | cons i is ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨L ∘ₗ (LinearMap.id - (pderiv i).toLinearMap), fun p ↦ by
        rw [mixedDifferential_cons, hL]
        rfl⟩

/-- **Mixed determinant polynomial.** For square complex matrices $A_1, \dots, A_m$ whose rows and
columns are indexed by a finite set $d$, the mixed determinant polynomial is
$\det(x I + \sum_{i=1}^m z_i A_i)$, viewed as a polynomial with complex coefficients in the
$m + 1$ variables $x, z_1, \dots, z_m$, where $I$ is the identity matrix. -/
public noncomputable def mixedDetPolynomial {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) : MvPolynomial (Unit ⊕ Fin m) ℂ :=
  Matrix.det
    (Matrix.scalar d (X (Sum.inl ())) +
      ∑ i, (X (Sum.inr i) : MvPolynomial (Unit ⊕ Fin m) ℂ) •
        (A i).map (C : ℂ → MvPolynomial (Unit ⊕ Fin m) ℂ))

/-- **Values of the mixed determinant polynomial.** Let $A_1, \dots, A_m$ be square complex
matrices whose rows and columns are indexed by a finite set $d$. For all complex numbers
$x, z_1, \dots, z_m$, the value of the mixed determinant polynomial of $A_1, \dots, A_m$ at the
point $(x, z_1, \dots, z_m)$ is $\det(x I + \sum_{i=1}^m z_i A_i)$. -/
public theorem eval_mixedDetPolynomial {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (z : Unit ⊕ Fin m → ℂ) :
    MvPolynomial.eval z (mixedDetPolynomial A) =
      Matrix.det (Matrix.scalar d (z (Sum.inl ())) + ∑ i, z (Sum.inr i) • A i) := by
  rw [mixedDetPolynomial, RingHom.map_det]
  congr 1
  ext j k
  simp only [Matrix.add_apply, map_add, Matrix.sum_apply, map_sum, Matrix.smul_apply]
  by_cases hjk : j = k <;> simp [Matrix.scalar_apply, hjk]

private noncomputable def ksSpecializeAt {σ R : Type*} [CommRing R]
    (i : σ) [DecidableEq σ] (x : σ → R) (p : MvPolynomial σ R) : Polynomial R :=
  eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else Polynomial.C (x j)) p

private lemma ksSpecializeAt_pderiv {σ R : Type*} [CommRing R]
    (i : σ) [DecidableEq σ] (x : σ → R) (p : MvPolynomial σ R) :
    ksSpecializeAt i x (pderiv i p) = Polynomial.derivative (ksSpecializeAt i x p) := by
  unfold ksSpecializeAt
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
      rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, hp]
      by_cases hji : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne hji, hji]

private lemma ksEval_specializeAt {σ R : Type*} [CommRing R]
    (i : σ) [DecidableEq σ] (x : σ → R) (t : R) (p : MvPolynomial σ R) :
    Polynomial.eval t (ksSpecializeAt i x p) =
      MvPolynomial.eval (Function.update x i t) p := by
  rw [ksSpecializeAt, ← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a ↦ by simp) fun j ↦ ?_
  by_cases hji : j = i <;> simp [hji]

private noncomputable def ksMixedDetBaseMatrix
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (z : Unit ⊕ Fin m → ℂ) :
    Matrix d d ℂ :=
  Matrix.scalar d (z (Sum.inl ())) +
    ∑ j ∈ Finset.univ.erase i, z (Sum.inr j) • A j

/-- For matrices `A : Fin m → Matrix d d ℂ` with `d` finite, an index `i : Fin m`, a point `z` and
`t : ℂ`, fixing every variable of `mixedDetPolynomial A` other than `Sum.inr i` to its value at `z`
and evaluating the resulting polynomial at `t` gives
`det (ksMixedDetBaseMatrix A i z + t • A i)`. -/
private lemma ksEval_specializeAt_mixedDetPolynomial {m : ℕ} {d : Type*} [Fintype d]
    [DecidableEq d] (A : Fin m → Matrix d d ℂ) (i : Fin m) (z : Unit ⊕ Fin m → ℂ) (t : ℂ) :
    Polynomial.eval t (ksSpecializeAt (Sum.inr i) z (mixedDetPolynomial A)) =
      Matrix.det (ksMixedDetBaseMatrix A i z + t • A i) := by
  rw [ksEval_specializeAt, eval_mixedDetPolynomial, ksMixedDetBaseMatrix,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
    Function.update_of_ne Sum.inl_ne_inr, Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Sum.inr_injective.ne (Finset.ne_of_mem_erase hj))],
    add_assoc, add_comm (t • A i)]

/-- Let `R` be a commutative ring and `σ` a type with decidable equality. For `i : σ`,
`x : σ → R`, `t : R` and `p : MvPolynomial σ R`, evaluating the partial derivative
`pderiv i p` at `Function.update x i t` equals evaluating at `t` the derivative of the
polynomial obtained from `p` by fixing every variable `j ≠ i` to `x j`. -/
private lemma ksEval_update_pderiv {σ R : Type*} [CommRing R]
    (i : σ) [DecidableEq σ] (x : σ → R) (t : R) (p : MvPolynomial σ R) :
    MvPolynomial.eval (Function.update x i t) (pderiv i p) =
      (ksSpecializeAt i x p).derivative.eval t := by
  rw [← ksEval_specializeAt, ksSpecializeAt_pderiv]

/-- **Rank-one coefficients make the mixed determinant polynomial affine.** Let
$A_1, \dots, A_m$ be square complex matrices whose rows and columns are indexed by a finite set
$d$, and suppose that $A_i = u v^{\mathsf T}$ for some index $i$ and vectors
$u, v \in \mathbb{C}^d$. Consider the mixed determinant polynomial
$\det(x I + \sum_{j=1}^m z_j A_j)$ in the variables $x, z_1, \dots, z_m$, where $I$ is the
identity matrix. Then its second partial derivative with respect to $z_i$ is zero; equivalently,
it has degree at most one in $z_i$. -/
public theorem mixedDetPolynomial_pderiv_sq_eq_zero_of_eq_vecMulVec
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (u v : d → ℂ)
    (hi : A i = Matrix.vecMulVec u v) :
    pderiv (Sum.inr i) (pderiv (Sum.inr i) (mixedDetPolynomial A)) = 0 := by
  apply MvPolynomial.funext
  intro z
  let B := ksMixedDetBaseMatrix A i z
  have hq : ksSpecializeAt (Sum.inr i) z (mixedDetPolynomial A) =
      Polynomial.C (Matrix.det B) + Polynomial.X *
        Polynomial.C (Matrix.det (B + Matrix.vecMulVec u v) - Matrix.det B) := by
    apply Polynomial.funext
    intro t
    rw [ksEval_specializeAt_mixedDetPolynomial, hi, Matrix.det_add_smul_vecMulVec]
    simp [B]
  rw [map_zero, ← Function.update_eq_self (Sum.inr i) z, ksEval_update_pderiv,
    ksSpecializeAt_pderiv, hq]
  simp

/-- **Mixed characteristic polynomial.** For square complex matrices $A_1, \dots, A_m$ whose rows
and columns are indexed by a finite set $d$, consider the mixed determinant polynomial
$\det(x I + \sum_{i=1}^m z_i A_i)$ in the variables $x, z_1, \dots, z_m$, where $I$ is the
identity matrix. The mixed characteristic polynomial is the polynomial in $x$ with complex
coefficients obtained by applying the operator $\prod_{i=1}^m (1 - \partial_{z_i})$ to it and
then setting $z_1 = \dots = z_m = 0$. -/
public noncomputable def mixedCharacteristicPolynomial {m : ℕ} {d : Type*}
    [Fintype d] [DecidableEq d] (A : Fin m → Matrix d d ℂ) : Polynomial ℂ :=
  eval₂Hom Polynomial.C
      (Sum.elim (fun _ ↦ Polynomial.X) (fun _ ↦ 0))
    (mixedDifferential (List.finRange m |>.map Sum.inr) (mixedDetPolynomial A))

private def ksAgreeAtZero {σ : Type*} [DecidableEq σ]
    (i : σ) (p q : MvPolynomial σ ℂ) : Prop :=
  ∀ z, MvPolynomial.eval (Function.update z i 0) p =
    MvPolynomial.eval (Function.update z i 0) q

private lemma ksAgreeAtZero_pderiv_of_ne {σ : Type*} [DecidableEq σ]
    {i j : σ} {p q : MvPolynomial σ ℂ} (hji : j ≠ i)
    (h : ksAgreeAtZero i p q) : ksAgreeAtZero i (pderiv j p) (pderiv j q) := by
  intro z
  let x := Function.update z i 0
  have hspecial : ksSpecializeAt j x p = ksSpecializeAt j x q := by
    apply Polynomial.funext
    intro t
    rw [ksEval_specializeAt, ksEval_specializeAt]
    rw [Function.update_comm hji.symm]
    exact h (Function.update z j t)
  change MvPolynomial.eval x (pderiv j p) = MvPolynomial.eval x (pderiv j q)
  rw [← Function.update_eq_self j x, ksEval_update_pderiv, ksEval_update_pderiv, hspecial]

private lemma ksAgreeAtZero_mixedDifferential {σ : Type*} [DecidableEq σ]
    {i : σ} {p q : MvPolynomial σ ℂ} (is : List σ) (hi : i ∉ is)
    (h : ksAgreeAtZero i p q) :
    ksAgreeAtZero i (mixedDifferential is p) (mixedDifferential is q) := by
  induction is generalizing p q with
  | nil => exact h
  | cons j js ih =>
      rw [List.mem_cons, not_or] at hi
      rw [mixedDifferential_cons, mixedDifferential_cons]
      exact ih hi.2 fun z ↦ by
        rw [map_sub, map_sub, h z, ksAgreeAtZero_pderiv_of_ne (Ne.symm hi.1) h z]

private lemma ksEval_one_sub_pderiv_mixedDetPolynomial
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (z : Unit ⊕ Fin m → ℂ) :
    MvPolynomial.eval (Function.update z (Sum.inr i) 0)
        (mixedDetPolynomial A - pderiv (Sum.inr i) (mixedDetPolynomial A)) =
      Matrix.det (ksMixedDetBaseMatrix A i z) -
        Matrix.detLinear (ksMixedDetBaseMatrix A i z) (A i) := by
  set B := ksMixedDetBaseMatrix A i z
  have hq : ksSpecializeAt (Sum.inr i) z (mixedDetPolynomial A) = Matrix.det
      (B.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (A i).map Polynomial.C) := by
    apply Polynomial.funext
    intro t
    rw [ksEval_specializeAt_mixedDetPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simpa [B] using mul_comm _ _
  rw [map_sub, ksEval_update_pderiv, ← ksEval_specializeAt,
    ksEval_specializeAt_mixedDetPolynomial, zero_smul, add_zero, hq,
    ← Matrix.coeff_one_det_add_X_smul, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative]
  simp [B]

private lemma ksMixedDetBaseMatrix_update
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (C : Matrix d d ℂ)
    (z : Unit ⊕ Fin m → ℂ) :
    ksMixedDetBaseMatrix (Function.update A i C) i z = ksMixedDetBaseMatrix A i z := by
  unfold ksMixedDetBaseMatrix
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma ksAgreeAtZero_one_sub_pderiv_update_sum
    {m : ℕ} {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (w : ι → ℝ)
    (C : ι → Matrix d d ℂ) (hsum : ∑ a, w a = 1) :
    ksAgreeAtZero (Sum.inr i)
      (mixedDetPolynomial (Function.update A i (∑ a, (w a : ℂ) • C a)) -
        pderiv (Sum.inr i)
          (mixedDetPolynomial (Function.update A i (∑ a, (w a : ℂ) • C a))))
      (∑ a, (w a : ℂ) •
        (mixedDetPolynomial (Function.update A i (C a)) -
          pderiv (Sum.inr i) (mixedDetPolynomial (Function.update A i (C a))))) := by
  intro z
  have hsumC : (∑ a, (w a : ℂ)) = 1 := by
    simpa using congrArg Complex.ofRealHom hsum
  rw [map_sum]
  simp only [smul_eval, ksEval_one_sub_pderiv_mixedDetPolynomial, ksMixedDetBaseMatrix_update,
    Function.update_self, Matrix.detLinear_sum_smul, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumC, one_mul]

/-- The mixed characteristic polynomial of `A : Fin m → Matrix d d ℂ` at `x` comes from
`mixedDetPolynomial A` by applying `1 - ∂` in each variable `Sum.inr i`, `i : Fin m` (the
operator `mixedDifferential`), and then evaluating with every `Sum.inl` variable at `x` and every
`Sum.inr` variable at `0`. -/
theorem ksEval_mixedCharacteristicPolynomial
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (x : ℂ) :
    Polynomial.eval x (mixedCharacteristicPolynomial A) =
      MvPolynomial.eval (Sum.elim (fun _ ↦ x) (fun _ ↦ 0))
        (mixedDifferential ((List.finRange m).map Sum.inr) (mixedDetPolynomial A)) := by
  rw [mixedCharacteristicPolynomial, ← Polynomial.coe_evalRingHom, ← RingHom.comp_apply]
  congr 1
  exact MvPolynomial.ringHom_ext (fun a ↦ by simp) (by rintro (_ | i) <;> simp)

private lemma ksEval_neg_one_eq_eval_zero_sub_derivative (q : Polynomial ℂ)
    (h : Polynomial.derivative (Polynomial.derivative q) = 0) :
    q.eval (-1) = q.eval 0 - q.derivative.eval 0 := by
  have hd : q.derivative.natDegree = 0 := Polynomial.derivative_eq_zero.mp h
  have hn : q.natDegree ≤ 1 := by
    rw [Polynomial.natDegree_derivative] at hd
    omega
  rw [Polynomial.eq_X_add_C_of_degree_le_one
    (Polynomial.degree_le_of_natDegree_le hn)]
  simp
  ring

private lemma ksEval_one_sub_pderiv_zero_eq_eval_neg_one
    {σ : Type*} [DecidableEq σ] (i : σ) (x : σ → ℂ) (p : MvPolynomial σ ℂ)
    (h : pderiv i (pderiv i p) = 0) :
    MvPolynomial.eval (Function.update x i 0) (p - pderiv i p) =
      MvPolynomial.eval (Function.update x i (-1)) p := by
  rw [map_sub, ksEval_update_pderiv, ← ksEval_specializeAt, ← ksEval_specializeAt,
    ksEval_neg_one_eq_eval_zero_sub_derivative]
  rw [← ksSpecializeAt_pderiv, ← ksSpecializeAt_pderiv, h]
  simp [ksSpecializeAt]

private def ksSetVariables {σ : Type*} [DecidableEq σ]
    (is : List σ) (a : ℂ) (x : σ → ℂ) : σ → ℂ :=
  fun j ↦ if j ∈ is then a else x j

private lemma ksSetVariables_cons {σ : Type*} [DecidableEq σ]
    (i : σ) (is : List σ) (a : ℂ) (x : σ → ℂ) :
    ksSetVariables (i :: is) a x = Function.update (ksSetVariables is a x) i a := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [ksSetVariables]
  · simp [ksSetVariables, hji]

private lemma ksSetVariables_update_of_not_mem {σ : Type*} [DecidableEq σ]
    (i : σ) (is : List σ) (a b : ℂ) (x : σ → ℂ) (hi : i ∉ is) :
    ksSetVariables is a (Function.update x i b) =
      Function.update (ksSetVariables is a x) i b := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [ksSetVariables, hi]
  · simp [ksSetVariables, hji]

private lemma ksEval_mixedDifferential_zero_eq_eval_neg_one
    {σ : Type*} [DecidableEq σ] (is : List σ) (p : MvPolynomial σ ℂ) (x : σ → ℂ)
    (hnodup : is.Nodup) (hmulti : ∀ i ∈ is, pderiv i (pderiv i p) = 0) :
    MvPolynomial.eval (ksSetVariables is 0 x) (mixedDifferential is p) =
      MvPolynomial.eval (ksSetVariables is (-1) x) p := by
  induction is generalizing p x with
  | nil => rfl
  | cons i is ih =>
      rw [List.nodup_cons] at hnodup
      have hqi : pderiv i (pderiv i (mixedDifferential is p)) = 0 := by
        obtain ⟨L, hL⟩ := exists_mixedDifferential_linear is
        rw [pderiv_mixedDifferential, pderiv_mixedDifferential, hmulti i (by simp), hL, map_zero]
      rw [mixedDifferential_eq_of_perm (List.perm_append_singleton i is).symm,
        mixedDifferential_append, ksSetVariables_cons, ksSetVariables_cons,
        mixedDifferential_cons, mixedDifferential_nil,
        ksEval_one_sub_pderiv_zero_eq_eval_neg_one i _ _ hqi,
        ← ksSetVariables_update_of_not_mem i is 0 (-1) x hnodup.1,
        ih p _ hnodup.2 fun j hj ↦ hmulti j (by simp [hj]),
        ksSetVariables_update_of_not_mem i is (-1) (-1) x hnodup.1]

/-- **The mixed characteristic polynomial is affine in each matrix.** Let $A_1, \dots, A_m$ be
square complex matrices whose rows and columns are indexed by a finite set $d$, and fix an index
$i$. Let $(C_a)_{a \in \iota}$ be a family of such matrices indexed by a finite set $\iota$, with
real weights $w_a$, not necessarily nonnegative, such that $\sum_a w_a = 1$. Then the mixed
characteristic polynomial of the family obtained from $A_1, \dots, A_m$ by replacing $A_i$ with
$\sum_a w_a C_a$ equals $\sum_a w_a \mu_a$, where $\mu_a$ is the mixed characteristic polynomial of
the family obtained by replacing $A_i$ with $C_a$. -/
public theorem mixedCharacteristicPolynomial_update_sum
    {m : ℕ} {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (w : ι → ℝ)
    (C : ι → Matrix d d ℂ) (hsum : ∑ a, w a = 1) :
    mixedCharacteristicPolynomial (Function.update A i (∑ a, (w a : ℂ) • C a)) =
      ∑ a, (w a : ℂ) • mixedCharacteristicPolynomial (Function.update A i (C a)) := by
  let rest : List (Unit ⊕ Fin m) := ((List.finRange m).erase i).map Sum.inr
  have hperm : ((List.finRange m).map Sum.inr).Perm ((Sum.inr i : Unit ⊕ Fin m) :: rest) :=
    (List.perm_cons_erase (List.mem_finRange i)).map Sum.inr
  have hnot : Sum.inr i ∉ rest := by
    simpa [rest] using (List.nodup_finRange m).not_mem_erase
  apply Polynomial.funext
  intro x
  let z : Unit ⊕ Fin m → ℂ := Sum.elim (fun _ ↦ x) (fun _ ↦ 0)
  have hz : Function.update z (Sum.inr i) 0 = z := Function.update_eq_self (Sum.inr i) z
  have hmem (A' : Fin m → Matrix d d ℂ) :
      Polynomial.eval x (mixedCharacteristicPolynomial A') = MvPolynomial.eval z
        (mixedDifferential rest (mixedDetPolynomial A' -
          pderiv (Sum.inr i) (mixedDetPolynomial A'))) := by
    rw [ksEval_mixedCharacteristicPolynomial, mixedDifferential_eq_of_perm hperm,
      mixedDifferential_cons]
  have h := ksAgreeAtZero_mixedDifferential rest hnot
    (ksAgreeAtZero_one_sub_pderiv_update_sum A i w C hsum) z
  obtain ⟨L, hL⟩ := exists_mixedDifferential_linear rest
  rw [hz] at h
  rw [hmem, h, hL, map_sum, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, ← hL, smul_eval, Polynomial.eval_smul, hmem, smul_eq_mul]

/-- **The mixed characteristic polynomial along a line.** Let $A_1, \dots, A_m$ be square complex
matrices whose rows and columns are indexed by a finite set $d$, fix an index $i$, let $B$ and
$C$ be two such matrices and let $t$ be a real number. Write $\mu_M$ for the mixed
characteristic polynomial of the family obtained from $A_1, \dots, A_m$ by replacing $A_i$ with
$M$. Then $\mu_{(1 - t) B + t C} = (1 - t)\, \mu_B + t\, \mu_C$. -/
public theorem mixedCharacteristicPolynomial_update_affine
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (i : Fin m) (B C : Matrix d d ℂ) (t : ℝ) :
    mixedCharacteristicPolynomial
        (Function.update A i ((1 - (t : ℂ)) • B + (t : ℂ) • C)) =
      (1 - (t : ℂ)) • mixedCharacteristicPolynomial (Function.update A i B) +
        (t : ℂ) • mixedCharacteristicPolynomial (Function.update A i C) := by
  simpa using mixedCharacteristicPolynomial_update_sum A i ![1 - t, t] ![B, C] (by simp)

/-- **Mixed characteristic polynomials of outer products.** Let $A_1, \dots, A_m$ be square
complex matrices whose rows and columns are indexed by a finite set $d$, and suppose that
$A_i = u_i v_i^{\mathsf T}$ for vectors $u_i, v_i \in \mathbb{C}^d$, for every $i$. Then the
mixed characteristic polynomial of $A_1, \dots, A_m$ equals the characteristic polynomial of the
sum $\sum_{i=1}^m A_i$, that is, the polynomial $\det(x I - \sum_{i=1}^m A_i)$ in the variable
$x$, where $I$ is the identity matrix. -/
public theorem mixedCharacteristicPolynomial_eq_charpoly_sum_of_eq_vecMulVec
    {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ) (u v : Fin m → d → ℂ)
    (hA : ∀ i, A i = Matrix.vecMulVec (u i) (v i)) :
    mixedCharacteristicPolynomial A = Matrix.charpoly (∑ i, A i) := by
  apply Polynomial.funext
  intro x
  have hmulti : ∀ i ∈ (List.finRange m).map Sum.inr,
      pderiv (i : Unit ⊕ Fin m) (pderiv i (mixedDetPolynomial A)) = 0 := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk
    exact mixedDetPolynomial_pderiv_sq_eq_zero_of_eq_vecMulVec A i (u i) (v i) (hA i)
  have hset (a : ℂ) : ksSetVariables ((List.finRange m).map Sum.inr) a
      (Sum.elim (fun _ ↦ x) (fun _ ↦ 0)) = Sum.elim (fun _ : Unit ↦ x) (fun _ ↦ a) := by
    funext k
    rcases k with _ | i <;> simp [ksSetVariables]
  rw [ksEval_mixedCharacteristicPolynomial, ← hset, ksEval_mixedDifferential_zero_eq_eval_neg_one
    _ _ _ ((List.nodup_finRange m).map Sum.inr_injective) hmulti, hset, eval_mixedDetPolynomial,
    Matrix.eval_charpoly]
  simp [sub_eq_add_neg]

/-- **Mixed characteristic polynomial of a single $1 \times 1$ matrix.** For every complex number
$a$, the mixed characteristic polynomial of the family consisting of the single $1 \times 1$
complex matrix $(a)$ is the polynomial $x - a$ in the variable $x$, which is the characteristic
polynomial of $(a)$. -/
public theorem mixedCharacteristicPolynomial_fin_one (a : ℂ) :
    mixedCharacteristicPolynomial (m := 1) (d := Fin 1)
      (fun _ ↦ !![a]) = Polynomial.X - Polynomial.C a := by
  simp only [mixedCharacteristicPolynomial, mixedDifferential, mixedDetPolynomial,
    Matrix.scalar_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Matrix.det_unique, Matrix.add_apply, Matrix.diagonal_apply_eq,
    Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    smul_eq_mul, List.finRange_succ, Nat.reduceAdd, List.finRange_zero, List.map_nil, List.map_cons,
    List.foldl_cons, map_add, pderiv_X, ne_eq, reduceCtorEq, not_false_eq_true,
    Pi.single_eq_of_ne, Derivation.leibniz, derivation_C, mul_zero, Pi.single_eq_same, mul_one,
    zero_add, List.foldl_nil, coe_eval₂Hom]
  change (eval₂Hom Polynomial.C (Sum.elim (fun _ ↦ Polynomial.X) (fun _ ↦ 0)))
      (X (Sum.inl ()) + X (Sum.inr 0) * C a - C a) = _
  rw [map_sub, map_add, map_mul]
  simp only [eval₂Hom_X', eval₂Hom_C, Sum.elim_inl, Sum.elim_inr, zero_mul, add_zero]

end MathlibExt.Analysis.CStarAlgebra.KadisonSinger
