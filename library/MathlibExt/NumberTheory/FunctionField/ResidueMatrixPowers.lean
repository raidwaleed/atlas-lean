/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Algebraicity from entrywise powers

Clearing the determinant of a matrix equation puts the successive powers of any
one entry in a fixed finitely generated module, up to nonzero factors.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {R S ι : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  [Fintype ι] [DecidableEq ι]

/-- Suppose that for infinitely many distinct natural exponents `e n`, the entrywise
power of `Z` satisfies `A n * Z.map (· ^ e n) = B n * Z` after extending scalars, where
`A n` and `B n` have entries in a domain `R` and `det (A n)` is nonzero. Each entry of
`Z` is then algebraic over `R`. -/
public theorem algebraic_of_matrix_powers (Z : Matrix ι ι S) (A B : ℕ → Matrix ι ι R)
    (e : ℕ → ℕ) (he : Function.Injective e) (ha : ∀ n, (A n).det ≠ 0)
    (hz : ∀ n, (algebraMap R S).mapMatrix (A n) * Z.map (· ^ e n) =
      (algebraMap R S).mapMatrix (B n) * Z) (i j : ι) : IsAlgebraic R (Z i j) := by
  classical
  let f := algebraMap R S
  let M (n : ℕ) := (A n).adjugate * B n
  have hM (n : ℕ) : f.mapMatrix (M n) * Z = f (A n).det • Z.map (· ^ e n) := by
    rw [show M n = _ from rfl, map_mul, mul_assoc, ← hz n, ← mul_assoc, ← map_mul,
      adjugate_mul]
    have hsm (r : R) : f.mapMatrix (r • (1 : Matrix ι ι R)) = f r • (1 : Matrix ι ι S) := by
      ext a b
      simp [Matrix.one_apply, apply_ite f]
    rw [hsm, smul_mul_assoc, one_mul]
  obtain ⟨s, g, hg, k, hk, hne⟩ := not_linearIndependent_iff.mp
    (Module.Finite.not_linearIndependent_of_infinite (R := R) M)
  refine ⟨∑ n ∈ s, C (g n * (A n).det) * X ^ e n, ?_, ?_⟩
  · intro h
    apply_fun fun p => p.coeff (e k) at h
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, he.eq_iff, sum_ite_eq, hk, ite_true,
      coeff_zero] at h
    exact mul_ne_zero hne (ha k) h
  have hzero : (∑ n ∈ s, f (g n * (A n).det) • Z.map (· ^ e n)) = 0 := by
    calc
      _ = ∑ n ∈ s, f.mapMatrix (g n • M n) * Z := by
        refine sum_congr rfl fun n _ => ?_
        have hm : f.mapMatrix (g n • M n) = f (g n) • f.mapMatrix (M n) := by
          ext a b
          simp
        rw [hm, smul_mul_assoc, hM, smul_smul, map_mul]
      _ = 0 := by rw [← sum_mul, ← map_sum, hg, map_zero, zero_mul]
  have h := congrArg (fun L : Matrix ι ι S => L i j) hzero
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.zero_apply,
    map_sum, map_mul, aeval_C, map_pow, aeval_X, f] using h

end MetaMathlibExt.PolynomialCharacter
