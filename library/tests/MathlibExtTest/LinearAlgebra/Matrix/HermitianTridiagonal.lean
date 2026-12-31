/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianTridiagonal
import Mathlib.Tactic.NormNum

open MathlibExt Matrix Polynomial
open scoped ComplexOrder ComplexConjugate

-- In dimension one neither off-diagonal entry contributes to the threshold.
example (a : ℝ) (b : ℂ) :
    let A := Matrix.of fun i j : Fin 1 => if i = j then (a : ℂ) else
      if i.val + 1 = j.val then b else if j.val + 1 = i.val then conj b else 0
    A.PosSemidef ↔ 0 ≤ a := by
  simpa only [Nat.cast_one, one_add_one_eq_two, Real.cos_pi_div_two, mul_zero] using
    (tridiagonal_hermitian_eigenvalues 1 a b le_rfl).2.2

-- For b = 0 the phase is one, so the sine modes still give nonzero vectors.
example {n : ℕ} (k : Fin n) :
    let θ := ((k.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ)
    (fun j : Fin n => (Real.sin (((j.val : ℝ) + 1) * θ) : ℂ)) ≠ 0 := by
  simpa using (tridiagonal_hermitian_eigenvector 0 0 k).1

-- A zero off-diagonal leaves all n copies of the same factor.
example (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    (diagonal (fun _ : Fin n => (a : ℂ))).charpoly = (X - C (a : ℂ)) ^ n := by
  have h := (tridiagonal_hermitian_eigenvalues n a 0 hn).1
  simpa [Matrix.diagonal, Matrix.diagonal_apply] using h

-- For imaginary off-diagonal i in size two the threshold is one.
example (a : ℝ) :
    let A := Matrix.of fun i j : Fin 2 => if i = j then (a : ℂ) else
      if i.val + 1 = j.val then Complex.I else if j.val + 1 = i.val then -Complex.I else 0
    A.PosSemidef ↔ 1 ≤ a := by
  have h := (tridiagonal_hermitian_eigenvalues 2 a Complex.I (by decide)).2.2
  norm_num [Real.cos_pi_div_three] at h
  exact h
