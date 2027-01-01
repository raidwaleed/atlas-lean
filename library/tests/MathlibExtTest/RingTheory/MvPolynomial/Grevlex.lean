/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.RingTheory.Regular.IsSMulRegular
import MathlibExt.RingTheory.MvPolynomial.Grevlex

/-! Comparisons in the graded reverse lexicographic order, and its two last-variable properties. -/

open Finsupp MvPolynomial
open MathlibExt.Algebra.LinearDeterminantalSquarefreeInitialOWR824Problem003Wanted (initialIdeal)
open MathlibExt.RingTheory.MvPolynomial.Grevlex (grevlex)
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type*) [Field k]

/-- The variables decrease: if `i < j`, then `x_j ≺ x_i`. -/
example (n : ℕ) (hn : 1 ≤ n) {i j : Fin n} (h : i < j) :
    single j 1 ≺[(grevlex k n hn).1] single i 1 :=
  ((grevlex k n hn).2.1 _ _).mpr <| .inr ⟨by simp, j, by simp [h.ne'], fun r hr ↦ by
    simp [hr.ne', (h.trans hr).ne']⟩

/-- In three variables, `x₁ x₃ ≺ x₂²`, as `x₃` divides only the first monomial. -/
example :
    single 0 1 + single 2 1 ≺[(grevlex k 3 Nat.one_le_ofNat).1] single (1 : Fin 3) 2 :=
  ((grevlex k 3 _).2.1 _ _).mpr <| .inr ⟨by simp, 2, by simp, by decide⟩

/-- The graded lexicographic order, whose ties are broken at the first variable, disagrees. -/
example : single (1 : Fin 3) 2 ≺[MonomialOrder.degLex] single 0 1 + single 2 1 :=
  MonomialOrder.degLex_lt_iff.mpr <| DegLex.lt_iff.mpr <| .inr ⟨by simp, 0, by simp, by simp⟩

/-- A single higher degree outweighs every tie-break: `x₁ ≺ x₂²`. -/
example : single (0 : Fin 2) 1 ≺[(grevlex k 2 Nat.one_le_ofNat).1] single 1 2 :=
  ((grevlex k 2 _).2.1 _ _).mpr <| .inl (by simp)

/-- As `x₃` does not divide the term `x₂²` of `x₁ x₃ + x₂²`, it does not divide the leading
monomial. -/
example : ¬(X 2 : MvPolynomial (Fin 3) k) ∣ monomial
    ((grevlex k 3 Nat.one_le_ofNat).1.degree (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) k)) 1 := by
  have hc : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) k).coeff (single 1 2) = 1 := by
    have h : (X 0 * X 2 : MvPolynomial (Fin 3) k).coeff (single 1 2) = 0 := by
      rw [X, X, monomial_mul_monomial, coeff_monomial, ite_eq_right]
      exact fun h ↦ by simpa using DFunLike.congr_fun h 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, X_pow_eq_monomial, coeff_monomial,
      ite_eq_left rfl, zero_add]
  have hf : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) k).IsHomogeneous 2 :=
    ((isHomogeneous_X k 0).mul (isHomogeneous_X k 2)).add (isHomogeneous_X_pow 1 2)
  have h0 : (X 0 * X 2 + X 1 ^ 2 : MvPolynomial (Fin 3) k) ≠ 0 := fun h ↦ by
    rw [h] at hc
    exact zero_ne_one hc
  intro h
  have := ((grevlex k 3 _).2.2.1 _ 2 hf h0).mp h (single 1 2) <| by
    rw [MvPolynomial.mem_support_iff, hc]
    exact one_ne_zero
  rw [hc, X_dvd_monomial] at this
  simp at this

/-- If a homogeneous prime ideal does not contain the last variable, that variable is a
non-zerodivisor modulo the initial ideal. -/
example (n : ℕ) (hn : 1 ≤ n) (I : Ideal (MvPolynomial (Fin n) k)) [hP : I.IsPrime]
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (hX : (X ⟨n - 1, Nat.sub_one_lt (by omega)⟩ : MvPolynomial (Fin n) k) ∉ I) :
    IsSMulRegular (MvPolynomial (Fin n) k ⧸ initialIdeal (grevlex k n hn).1 I)
      (X ⟨n - 1, Nat.sub_one_lt (by omega)⟩ : MvPolynomial (Fin n) k) :=
  (grevlex k n hn).2.2.2 I hI <| (isSMulRegular_quotient_iff_mem_of_smul_mem I _).mpr
    fun _ h ↦ (hP.mem_or_mem h).resolve_left hX
